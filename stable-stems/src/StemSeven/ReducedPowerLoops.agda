{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ReducedPowerLoops where

-- Three successive cohomology suspensions of the constructed map
-- give twice the integral cube reduced modulo three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn→ΩKn+10ₖ)
open import StemSeven.CupBinomial using (cube)
open import StemSeven.CubeReduction using (Y; op; add)
open import StemSeven.ReducedPower
open import StemSeven.LoopProducts using (product; correction)

step : (n : ℕ) {T : Pointed₀} → (coHomK-ptd (suc n) →∙ T) → (coHomK-ptd n →∙ Ω T)
step n f = (λ x → fst (Ω→ f) (Kn→ΩKn+1 n x)) ,
  cong (fst (Ω→ f)) (Kn→ΩKn+10ₖ n) ∙ snd (Ω→ f)

private
  twice : {A T : Pointed₀} → (A →∙ Ω T) → (A →∙ Ω T)
  twice f = (λ x → fst f x ∙ fst f x) , cong₂ _∙_ (snd f) (snd f) ∙ sym (rUnit refl)

module On (h : ThreeLaw) where
  open With h

  private
    abstract
      first : step 4 p₅ ≡ odd
      first = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-four)

      second : step 3 odd ≡ twice p₃
      second = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        correction p₄ odd (λ _ → refl) (Kn→ΩKn+1 3 x) ∙ cong₂ _∙_ (at-three x) (at-three x))

      third : step 2 (twice p₃) ≡ twice p₂
      third = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        product p₃ p₃ (twice p₃) (λ _ → refl) (Kn→ΩKn+1 2 x)
        ∙ cong₂ _∙_ (at-two x) (at-two x))

  abstract
    normalization : step 2 (step 3 (step 4 p₅)) ≡ twice p₂
    normalization = cong (step 2) (cong (step 3) first ∙ second) ∙ third

    value : (x : coHomK 2) → fst (step 2 (step 3 (step 4 p₅))) x ≡ fst op (cube x +ₖ cube x)
    value x = cong (λ f → fst f x) normalization ∙ sym (add (cube x) (cube x))
