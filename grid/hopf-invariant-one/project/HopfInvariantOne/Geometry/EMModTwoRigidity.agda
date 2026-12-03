{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMModTwoRigidity where

-- Pointed self-equivalences of the actual K(F₂,n) are pointed homotopic
-- to the identity.  The proof uses the two-element coefficient group,
-- the raw EM₁ presentation, and faithful looping in higher degrees.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as ⊥
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.HITs.EilenbergMacLane1 using (emloop-raw)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙; Ω≃∙)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (isHomogeneousEM; EM₁→∙Iso; EM≃ΩEM+1∙)
open import HopfInvariantOne.Geometry.EMCircleDetection
  using (looping-detects-EM-maps)

private
  variable
    ℓ ℓ' : Level

looping-detects-EM₁-maps : (G : AbGroup ℓ) (H : AbGroup ℓ')
  (f g : EM∙ G 1 →∙ EM∙ H 1)
  → Ω→ f ≡ Ω→ g → f ≡ g
looping-detects-EM₁-maps G H f g p =
  →∙Homogeneous≡ (isHomogeneousEM 1)
    (funExt (EM-raw'-elim G 1 (λ x → hLevelEM H 1 (f .fst x) (g .fst x))
      (λ x → cong (λ h → h .fst x) on-raw)))
  where
  inclusion : EM-raw'∙ G 1 →∙ EM∙ G 1
  inclusion = EM-raw'→EM G 1 , refl

  looped : Ω→ (f ∘∙ inclusion) ≡ Ω→ (g ∘∙ inclusion)
  looped = Ω→∘∙ f inclusion
    ∙ cong (_∘∙ Ω→ inclusion) p
    ∙ sym (Ω→∘∙ g inclusion)

  on-raw : f ∘∙ inclusion ≡ g ∘∙ inclusion
  on-raw = sym (Iso.ret (EM₁→∙Iso 0) (f ∘∙ inclusion))
    ∙ cong (Iso.inv (EM₁→∙Iso 0))
      (funExt λ x → cong (λ h → h .fst (emloop-raw x)) looped)
    ∙ Iso.ret (EM₁→∙Iso 0) (g ∘∙ inclusion)

loop-identity : (A : Pointed ℓ) → Ω→ (idfun∙ A) ≡ idfun∙ (Ω A)
loop-identity A = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ α → sym (rUnit α))

PointedEquivalenceRigid : Pointed ℓ → Type ℓ
PointedEquivalenceRigid A = (e : A ≃∙ A) → ≃∙map e ≡ idfun∙ A

private
  one₂ : Fin 2
  one₂ = 1 , tt

  zero-rigid : PointedEquivalenceRigid (EM∙ ℤ/2 0)
  zero-rigid e = →∙Homogeneous≡ (isHomogeneousEM 0)
    (funExt (ℤ/2-elim (e .snd) preserves-one))
    where
    injective : {x y : Fin 2} → e .fst .fst x ≡ e .fst .fst y → x ≡ y
    injective {x} {y} p = sym (retEq (e .fst) x)
      ∙ cong (invEq (e .fst)) p ∙ retEq (e .fst) y

    nonzero : e .fst .fst one₂ ≡ fzero → ⊥.⊥
    nonzero p = snotz (cong fst (injective (p ∙ sym (e .snd))))

    preserves-one : e .fst .fst one₂ ≡ one₂
    preserves-one = ℤ/2-elim
      {A = λ y → e .fst .fst one₂ ≡ y → e .fst .fst one₂ ≡ one₂}
      (λ p → ⊥.rec (nonzero p)) (λ p → p)
      (e .fst .fst one₂) refl

EM-mod2-self-equivalence-identity : (n : ℕ)
  → PointedEquivalenceRigid (EM∙ ℤ/2 n)
EM-mod2-self-equivalence-identity zero = zero-rigid
EM-mod2-self-equivalence-identity (suc zero) e =
  looping-detects-EM₁-maps ℤ/2 ℤ/2 (≃∙map e) (idfun∙ _)
    (subst PointedEquivalenceRigid (EM≃ΩEM+1∙ 0) zero-rigid (Ω≃∙ e)
      ∙ sym (loop-identity (EM∙ ℤ/2 1)))
EM-mod2-self-equivalence-identity (suc (suc n)) e =
  looping-detects-EM-maps ℤ/2 ℤ/2 n (≃∙map e) (idfun∙ _)
    (subst PointedEquivalenceRigid (EM≃ΩEM+1∙ (suc n))
      (EM-mod2-self-equivalence-identity (suc n)) (Ω≃∙ e)
      ∙ sym (loop-identity (EM∙ ℤ/2 (2 + n))))

-- In particular any two pointed equivalences from K(F₂,n) to an
-- arbitrary pointed type have equal underlying functions.  No target
-- connectedness or truncation premise is required.
EM-mod2-equivalences-pointwise : (n : ℕ) {B : Pointed ℓ}
  (e f : EM∙ ℤ/2 n ≃∙ B) (x : EM ℤ/2 n)
  → e .fst .fst x ≡ f .fst .fst x
EM-mod2-equivalences-pointwise n e f x =
  sym (secEq (f .fst) (e .fst .fst x))
  ∙ cong (f .fst .fst)
    (cong (λ h → h .fst x)
      (EM-mod2-self-equivalence-identity n
        (compEquiv∙ e (invEquiv∙ f))))
