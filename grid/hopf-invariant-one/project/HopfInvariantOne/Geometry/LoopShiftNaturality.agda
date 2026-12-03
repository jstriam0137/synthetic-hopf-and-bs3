{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopShiftNaturality where

-- Naturality of the exact loop-shift isomorphism used by the actual
-- relative groups.  Its bookkeeping transports are retained explicitly.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; flipΩPath; flipΩIso)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)

private
  variable
    ℓ : Level

flip-loop-map-path : {A B : Pointed ℓ} (q : ℕ) (f : A →∙ B)
  → PathP (λ i → flipΩPath {A = A} q i →∙ flipΩPath {A = B} q i)
    (Ω^→ (suc q) f) (Ω^→ q (Ω→ f))
flip-loop-map-path zero f = refl
flip-loop-map-path (suc q) f i = Ω→ (flip-loop-map-path q f i)

flip-loop-inverse-natural : {A B : Pointed ℓ} (q : ℕ) (f : A →∙ B)
  (x : typ ((Ω^ q) (Ω A)))
  → Iso.inv (flipΩIso {A = B} q) (Ω^→ q (Ω→ f) .fst x)
    ≡ Ω^→ (suc q) f .fst (Iso.inv (flipΩIso {A = A} q) x)
flip-loop-inverse-natural {A = A} q f x = fromPathP
  (λ i → flip-loop-map-path q f (~ i) .fst
    (transport-filler (sym (cong fst (flipΩPath {A = A} q))) x i))

loop-shift-natural-point : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
  (x : πAb n (Ω A) .fst)
  → homotopy-loop-shift-one n B .fst .fst (πAbMap n (Ω→ f) .fst x)
    ≡ πAbMap (suc n) f .fst (homotopy-loop-shift-one n A .fst .fst x)
loop-shift-natural-point n f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ x → cong ST.∣_∣₂ (flip-loop-inverse-natural (2 + n) f x))

loop-shift-natural : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
  → compGroupHom (πAbMap n (Ω→ f)) (GroupEquiv→GroupHom (homotopy-loop-shift-one n B))
    ≡ compGroupHom (GroupEquiv→GroupHom (homotopy-loop-shift-one n A)) (πAbMap (suc n) f)
loop-shift-natural n f = GroupHom≡ (funExt (loop-shift-natural-point n f))
