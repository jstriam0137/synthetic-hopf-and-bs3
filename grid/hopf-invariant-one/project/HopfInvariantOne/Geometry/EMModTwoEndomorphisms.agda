{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMModTwoEndomorphisms where

-- The entire pointed endomorphism type of each K(F₂,n), not merely
-- its equivalences: it consists exactly of the zero map and identity.
-- Hence the positive fundamental cohomology group has precisely those
-- two classes, without presupposing the free Steenrod computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (notIso; isSetBool)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (Iso-Bool-Fin2)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; pres0→GroupIsoℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomRed; coHom≅coHomRed)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.EMModTwoRigidity using (looping-detects-EM₁-maps; loop-identity)
open import HopfInvariantOne.Geometry.EMCircleDetection using (looping-detects-EM-maps)

K : ℕ → Pointed₀
K n = EM∙ ℤ/2 n

branch : ∀ {ℓ} (A : Pointed ℓ) → Bool → A →∙ A
branch A false = const∙ A A
branch A true = idfun∙ A

Classifies : ∀ {ℓ} → Pointed ℓ → Type ℓ
Classifies A = (f : A →∙ A) → Σ[ b ∈ Bool ] branch A b ≡ f

Distinct : ∀ {ℓ} → Pointed ℓ → Type ℓ
Distinct A = branch A false ≡ branch A true → Empty.⊥

private
  one₂ : Fin 2
  one₂ = 1 , tt

  classify-zero : Classifies (K 0)
  classify-zero f = ℤ/2-elim {A = λ y → f .fst one₂ ≡ y → Σ[ b ∈ Bool ] branch (K 0) b ≡ f}
    (λ p → false , →∙Homogeneous≡ (isHomogeneousEM 0)
      (funExt (ℤ/2-elim (sym (f .snd)) (sym p))))
    (λ p → true , →∙Homogeneous≡ (isHomogeneousEM 0)
      (funExt (ℤ/2-elim (sym (f .snd)) (sym p))))
    (f .fst one₂) refl

  distinct-zero : Distinct (K 0)
  distinct-zero equal = znots (cong (λ h → h .fst one₂ .fst) equal)

  loop-branch : ∀ {ℓ} (A : Pointed ℓ) (b : Bool) → Ω→ (branch A b) ≡ branch (Ω A) b
  loop-branch A false = Ω→const
  loop-branch A true = loop-identity A

  detect : ∀ n (f g : K (suc n) →∙ K (suc n)) → Ω→ f ≡ Ω→ g → f ≡ g
  detect zero = looping-detects-EM₁-maps ℤ/2 ℤ/2
  detect (suc n) = looping-detects-EM-maps ℤ/2 ℤ/2 n

classify : ∀ n → Classifies (K n)
classify zero = classify-zero
classify (suc n) f = b , detect n (branch (K (suc n)) b) f (loop-branch _ b ∙ result .snd)
  where
  result : Σ[ b ∈ Bool ] branch (Ω (K (suc n))) b ≡ Ω→ f
  result = subst Classifies (EM≃ΩEM+1∙ n) (classify n) (Ω→ f)
  b = result .fst

distinct : ∀ n → Distinct (K n)
distinct zero = distinct-zero
distinct (suc n) p = subst Distinct (EM≃ΩEM+1∙ n) (distinct n)
  (sym (loop-branch _ false) ∙ cong Ω→ p ∙ loop-branch _ true)

branch-injective : ∀ n (a b : Bool) → branch (K n) a ≡ branch (K n) b → a ≡ b
branch-injective n false false _ = refl
branch-injective n true true _ = refl
branch-injective n false true p = Empty.rec (distinct n p)
branch-injective n true false p = Empty.rec (distinct n (sym p))

endomorphism-iso : ∀ n → Iso Bool (K n →∙ K n)
endomorphism-iso n .Iso.fun = branch (K n)
endomorphism-iso n .Iso.inv f = classify n f .fst
endomorphism-iso n .Iso.sec f = classify n f .snd
endomorphism-iso n .Iso.ret b = branch-injective n _ b (classify n (branch (K n) b) .snd)

reduced-line : ∀ n → Iso Bool (coHomRed n ℤ/2 (K n))
reduced-line n = compIso (invIso (ST.setTruncIdempotentIso isSetBool))
  (ST.setTruncIso (endomorphism-iso n))

fundamental-line : ∀ n → Iso Bool (coHom (suc n) ℤ/2 (EM ℤ/2 (suc n)))
fundamental-line n = compIso (reduced-line (suc n)) (invIso (equivToIso (coHom≅coHomRed n ℤ/2 (K (suc n)) .fst)))

fundamental-zero : ∀ n → fundamental-line n .Iso.fun false ≡ ST.∣ (λ _ → pt (K (suc n))) ∣₂
fundamental-zero n = refl

fundamental-one : ∀ n → fundamental-line n .Iso.fun true ≡ ST.∣ (λ x → x) ∣₂
fundamental-one n = refl

module Fundamental (n : ℕ) where
  H : AbGroup ℓ-zero
  H = coHomGr (suc n) ℤ/2 (typ (K (suc n)))

  private
    code : Iso (H .fst) (ℤ/2 .fst)
    code = compIso (invIso (fundamental-line n)) (compIso notIso Iso-Bool-Fin2)

  zero-compute : code .Iso.fun (AbGroupStr.0g (H .snd)) ≡ fzero
  zero-compute = cong (λ b → Iso.fun (compIso notIso Iso-Bool-Fin2) b)
    (Iso.ret (fundamental-line n) false)

  generator-compute : code .Iso.fun ST.∣ (λ x → x) ∣₂ ≡ fone
  generator-compute = cong (λ b → Iso.fun (compIso notIso Iso-Bool-Fin2) b)
    (Iso.ret (fundamental-line n) true)

  group-line : AbGroupEquiv H ℤ/2
  group-line .fst = isoToEquiv code
  group-line .snd = pres0→GroupIsoℤ/2 {G = AbGroup→Group H} (isoToEquiv code) zero-compute
