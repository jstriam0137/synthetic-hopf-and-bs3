{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CupIteration where

-- A mod-two spherical generator at each positive degree, chosen
-- using the actual loop equivalence given by cup with S¹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; snotz)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; EM→ΩEM+1-0ₖ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import HopfInvariantOne.Geometry.CircleCupEquivalence using (circle-generator)
open import HopfInvariantOne.Geometry.CircleSuspensionStability
  using (cup-loop; cup-loop-equivalence; cup-loop-zero)

gen : (n : ℕ) → S₊ (suc n) → EM ℤ/2 (suc n)
gen zero = fst circle-generator
gen (suc n) north = 0ₖ _
gen (suc n) south = 0ₖ _
gen (suc n) (merid a i) = cup-loop (suc n) (gen n a) i

point : (n : ℕ) → gen n (ptSn (suc n)) ≡ 0ₖ _
point zero = refl
point (suc n) = refl

red : (n : ℕ) → coHomK (suc n) → EM ℤ/2 (suc n)
red n = Tr.rec (hLevelEM ℤ/2 (suc n)) (gen n)

private
  up : (n : ℕ) (s : S₊ (suc n)) →
    cong (red (suc n)) (Kn→ΩKn+1 (suc n) Tr.∣ s ∣ₕ) ≡ cup-loop (suc n) (gen n s)
  up n s = cong-∙ (gen (suc n)) (merid s) (sym (merid (ptSn (suc n))))
    ∙ cong (cup-loop (suc n) (gen n s) ∙_)
      (cong sym (cong (cup-loop (suc n)) (point n) ∙ cup-loop-zero (suc n)))
    ∙ sym (rUnit _)

abstract
  link : (n : ℕ) (x : coHomK (suc n)) →
    cong (red (suc n)) (Kn→ΩKn+1 (suc n) x) ≡ cup-loop (suc n) (red n x)
  link n = Tr.elim (λ _ → isOfHLevelPath (3 + n)
    (isOfHLevelPath' (3 + n) (hLevelEM ℤ/2 (2 + n)) _ _) _ _) (up n)

nonzero : (n : ℕ) → ((s : S₊ (suc n)) → gen n s ≡ 0ₖ _) → ⊥
nonzero zero h = snotz (cong fst (sym (retEq e fone) ∙ cong (invEq e)
  (z ∙ sym (EM→ΩEM+1-0ₖ {G = ℤ/2} 0)) ∙ retEq e fzero))
  where
  e = EM≃ΩEM+1 {G = ℤ/2} 0
  z : cong (gen 0) loop ≡ refl
  z = subst (λ g → cong g loop ≡ refl) (sym (funExt h)) refl
nonzero (suc n) h = nonzero n λ s → sym (retEq e (gen n s))
  ∙ cong (invEq e) (z s ∙ sym (cup-loop-zero (suc n))) ∙ retEq e (0ₖ _)
  where
  e = cup-loop-equivalence (suc n)
  z : (s : S₊ (suc n)) → cup-loop (suc n) (gen n s) ≡ refl
  z s = subst (λ g → cong g (merid s) ≡ cong g (merid (ptSn (suc n)))) (sym (funExt h)) refl
    ∙ cong (cup-loop (suc n)) (point n) ∙ cup-loop-zero (suc n)

