{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ConvolutionFiniteComparison where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.StageCohomologyInduction as Exact
private
  infixl 0 _>>=_
  _>>=_ : {A B : Type₀} → PT.∥ A ∥₁ → (A → PT.∥ B ∥₁) → PT.∥ B ∥₁
  x >>= f = PT.rec PT.squash₁ f x

-- The source need not be a tower of EM fibers. In particular its steps
-- may be the staircase maps of a convolution. The five cofiber LES
-- inductions use augmentation and exactness in the decreasing windows.
module At (X : ℕ → Pointed₀) (step : (s : ℕ) → X (suc s) →∙ X s)
  (upper : ℕ → ℕ) (descending : (s : ℕ) → upper (suc s) ≤ upper s) where
  source : TowerSix ℓ-zero
  source = record { X₀ = X 0 ; X₁ = X 1 ; X₂ = X 2 ; X₃ = X 3 ; X₄ = X 4 ; X₅ = X 5 ;
    i₀ = step 0 ; i₁ = step 1 ; i₂ = step 2 ; i₃ = step 3 ; i₄ = step 4 }
  private module E = Exact.ModTwo X step 4 upper descending using (module W; module Consequences)
  module From (base : E.W.BaseSurjective) (augmentation : E.W.AugmentationExact) (exact : E.W.HigherExact)
    {Y₀ : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates} (U : Realization Y₀ L₀ L₁ L₂ L₃ L₄)
    (φ₀ : X 0 →∙ Y₀) where
    private
      module R = Realization U using (tower; observations₀; observations₁; observations₂; observations₃; observations₄)
      module C = E.Consequences base augmentation exact using (module ComparisonStep)
      Bound : ℕ → EMCoordinates → Type₀
      Bound s L = (j : Fin (EMCoordinates.count L)) → EMCoordinates.degree L j ≤ upper s
    abstract
      comparison : Bound 0 L₀ → Bound 1 L₁ → Bound 2 L₂ → Bound 3 L₃ → Bound 4 L₄ → PT.∥ Σ[ h ∈ TowerSixMap source R.tower ] TowerSixMap.on₀ h ≡ φ₀ ∥₁
      comparison b₀ b₁ b₂ b₃ b₄ =
        C.ComparisonStep.merely-comparison-step {L = L₀} 0 (4 , refl) R.observations₀ φ₀ b₀ >>= λ { (φ₁ , ε₀) →
        C.ComparisonStep.merely-comparison-step {L = L₁} 1 (3 , refl) R.observations₁ φ₁ b₁ >>= λ { (φ₂ , ε₁) →
        C.ComparisonStep.merely-comparison-step {L = L₂} 2 (2 , refl) R.observations₂ φ₂ b₂ >>= λ { (φ₃ , ε₂) →
        C.ComparisonStep.merely-comparison-step {L = L₃} 3 (1 , refl) R.observations₃ φ₃ b₃ >>= λ { (φ₄ , ε₃) →
        C.ComparisonStep.merely-comparison-step {L = L₄} 4 ≤-refl R.observations₄ φ₄ b₄ >>= λ { (φ₅ , ε₄) →
          PT.∣ record { on₀ = φ₀ ; on₁ = φ₁ ; on₂ = φ₂ ; on₃ = φ₃ ; on₄ = φ₄ ; on₅ = φ₅ ;
            square₀ = ε₀ ; square₁ = ε₁ ; square₂ = ε₂ ; square₃ = ε₃ ; square₄ = ε₄ } , refl ∣₁ } } } } }
