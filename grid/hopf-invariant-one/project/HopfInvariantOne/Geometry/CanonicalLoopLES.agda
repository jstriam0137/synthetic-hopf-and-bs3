{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalLoopLES where

-- Actual abelian homotopy groups of the canonical pointed sequence
-- ΩA → ΩB → fiber(f) → A → B.  Each homomorphism is literally π_m of
-- the displayed pointed map, so the naturality proved at space level
-- applies without substituting a differently normalized LES boundary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→const)
open import Cubical.Homotopy.Group.Base using (πIso)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.BoundaryFiber as BF

private
  variable
    ℓ : Level

πAbMap-compose-point : {A B C : Pointed ℓ} (n : ℕ)
  (g : B →∙ C) (f : A →∙ B) (x : πAb n A .fst)
  → πAbMap n (g ∘∙ f) .fst x
    ≡ πAbMap n g .fst (πAbMap n f .fst x)
πAbMap-compose-point {C = C} n g f = ST.elim
  (λ _ → isProp→isSet (AbGroupStr.is-set (πAb n C .snd) _ _))
  (λ p → cong ST.∣_∣₂
    (funExt⁻ (cong fst (F.loop-composition (2 + n) g f)) p))

πAbMap-compose : {A B C : Pointed ℓ} (n : ℕ)
  (g : B →∙ C) (f : A →∙ B)
  → πAbMap n (g ∘∙ f) ≡ compGroupHom (πAbMap n f) (πAbMap n g)
πAbMap-compose n g f = GroupHom≡ (funExt (πAbMap-compose-point n g f))

πAbMap-square : {A B C D : Pointed ℓ} (n : ℕ)
  (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
  → b ∘∙ f ≡ g ∘∙ a → (x : πAb n A .fst)
  → πAbMap n b .fst (πAbMap n f .fst x)
    ≡ πAbMap n g .fst (πAbMap n a .fst x)
πAbMap-square n f g a b square x =
  sym (πAbMap-compose-point n b f x)
  ∙ cong (λ u → πAbMap n u .fst x) square
  ∙ πAbMap-compose-point n g a x

private
  loop-constant : {A B : Pointed ℓ} (r : ℕ)
    → Ω^→ r (const∙ A B) ≡ const∙ ((Ω^ r) A) ((Ω^ r) B)
  loop-constant zero = refl
  loop-constant (suc r) = cong Ω→ (loop-constant r) ∙ Ω→const

πAbMap-constant-zero : {A B : Pointed ℓ} (n : ℕ) (x : πAb n A .fst)
  → πAbMap n (const∙ A B) .fst x ≡ AbGroupStr.0g (πAb n B .snd)
πAbMap-constant-zero {A = A} {B = B} n = ST.elim
  (λ _ → isProp→isSet (AbGroupStr.is-set (πAb n B .snd) _ _))
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (loop-constant {A = A} {B = B} (2 + n))) p))

module Sequence {A B : Pointed ℓ} (f : A →∙ B) (n : ℕ) where
  private
    module P = FiberLES f
    module Q = FiberLES (F.boundary f)
    module K = BF.BoundaryFiber f

  projection : AbGroupHom (πAb n (fiber∙ f)) (πAb n A)
  projection = πAbMap n (F.projection f)

  forward : AbGroupHom (πAb n A) (πAb n B)
  forward = πAbMap n f

  boundary : AbGroupHom (πAb n (Ω B)) (πAb n (fiber∙ f))
  boundary = πAbMap n (F.boundary f)

  loop-forward : AbGroupHom (πAb n (Ω A)) (πAb n (Ω B))
  loop-forward = πAbMap n (Ω→ f)

  kernel-forward : (x : πAb n A .fst)
    → isInKer forward x → isInIm projection x
  kernel-forward x killed = PT.map
    (λ { (y , equal) → y , sym (funExt⁻ (P.projection-is-actual-map n) y) ∙ equal })
    (P.kernel-forward n x killed)

  forward-projection-zero : (x : πAb n (fiber∙ f) .fst)
    → forward .fst (projection .fst x) ≡ AbGroupStr.0g (πAb n B .snd)
  forward-projection-zero x =
    cong (forward .fst) (sym (funExt⁻ (P.projection-is-actual-map n) x))
    ∙ P.forward-projection-zero n x

  projection-boundary-zero : (x : πAb n (Ω B) .fst)
    → projection .fst (boundary .fst x) ≡ AbGroupStr.0g (πAb n A .snd)
  projection-boundary-zero x =
    sym (πAbMap-compose-point n (F.projection f) (F.boundary f) x)
    ∙ cong (λ u → πAbMap n u .fst x) K.projection-boundary-null
    ∙ πAbMap-constant-zero n x

  private
    fiber-equivalence : AbGroupEquiv (πAb n (fiber∙ (F.boundary f))) (πAb n (Ω A))
    fiber-equivalence = πIso K.canonical-equivalence (suc n)

    fiber-projection-compute : (y : πAb n (fiber∙ (F.boundary f)) .fst)
      → loop-forward .fst (fiber-equivalence .fst .fst y) ≡ Q.projection n .fst y
    fiber-projection-compute y =
      sym (πAbMap-compose-point n (Ω→ f) (≃∙map K.canonical-equivalence) y)
      ∙ cong (λ u → πAbMap n u .fst y) K.projection-square
      ∙ sym (funExt⁻ (Q.projection-is-actual-map n) y)

  kernel-boundary : (x : πAb n (Ω B) .fst)
    → isInKer boundary x → isInIm loop-forward x
  kernel-boundary x killed = PT.map
    (λ { (y , equal) → fiber-equivalence .fst .fst y , fiber-projection-compute y ∙ equal })
    (Q.kernel-forward n x killed)

  boundary-loop-forward-zero : (x : πAb n (Ω A) .fst)
    → boundary .fst (loop-forward .fst x)
      ≡ AbGroupStr.0g (πAb n (fiber∙ f) .snd)
  boundary-loop-forward-zero x =
    cong (boundary .fst)
      (sym (cong (loop-forward .fst) (secEq (fiber-equivalence .fst) x))
       ∙ fiber-projection-compute (invEq (fiber-equivalence .fst) x))
    ∙ Q.forward-projection-zero n (invEq (fiber-equivalence .fst) x)
