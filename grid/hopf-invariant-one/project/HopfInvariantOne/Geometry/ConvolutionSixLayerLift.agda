{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ConvolutionSixLayerLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
import HopfInvariantOne.Geometry.StageCohomologyInduction as Exact
import HopfInvariantOne.Geometry.ConvolutionFiniteComparison as Five
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof

module At (X : ℕ → Pointed₀) (step : (s : ℕ) → X (suc s) →∙ X s)
  (upper : ℕ → ℕ) (descending : (s : ℕ) → upper (suc s) ≤ upper s) where
  private module F = Five.At X step upper descending using (source; module From)
  private module L = Five.At (λ s → X (suc s)) (λ s → step (suc s)) (λ s → upper (suc s)) (λ s → descending (suc s)) using (source)
  module E = Exact.ModTwo X step 5 upper descending using (module W; module Consequences)
  module From (base : E.W.BaseSurjective) (augmentation : E.W.AugmentationExact) (higher : E.W.HigherExact)
    {Y : Pointed₀} {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
    (U : SixLayerRealization Y L₀ L₁ L₂ L₃ L₄ L₅) (φ₀ : X 0 →∙ Y) where
    private
      module R = SixLayerRealization U using (firstFive; earlyTower; lateTower; X₆; observations₅; module S₅)
      module C = E.Consequences base augmentation higher using (module ComparisonStep)
      4≤5 : 4 ≤ 5
      4≤5 = 1 , refl
      module Prefix = F.From base (λ p → augmentation (≤-trans p 4≤5))
        (λ s p → higher s (≤-trans p 4≤5)) R.firstFive φ₀ using (comparison)
    Bound : ℕ → EMCoordinates → Type₀
    Bound s K = ∀ (j : Fin (EMCoordinates.count K)) → EMCoordinates.degree K j ≤ upper s
    Early = TowerSixMap F.source R.earlyTower
    module On (h : Early) where
      private module H = TowerSixMap h
      Extension = Σ[ φ₆ ∈ (X 6 →∙ R.X₆) ] (R.S₅.projection ∘∙ φ₆ ≡ H.on₅ ∘∙ step 5)
      extend : Bound 5 L₅ → PT.∥ Extension ∥₁
      extend = C.ComparisonStep.merely-comparison-step {L = L₅} 5 ≤-refl R.observations₅ H.on₅
      module Completed (e : Extension) where
        late : TowerSixMap L.source R.lateTower
        late = record { on₀ = H.on₁ ; on₁ = H.on₂ ; on₂ = H.on₃ ; on₃ = H.on₄ ; on₄ = H.on₅ ; on₅ = e .fst ;
          square₀ = H.square₁ ; square₁ = H.square₂ ; square₂ = H.square₃ ; square₃ = H.square₄ ; square₄ = e .snd }
        module LastLayer = Cof.Construction (step 5) R.S₅.projection (e .fst) H.on₅ (sym (e .snd))
          using (map; quotient-square)
    Whole = Σ[ h ∈ Early ] ((TowerSixMap.on₀ h ≡ φ₀) × On.Extension h)
    abstract
      comparison : Bound 0 L₀ → Bound 1 L₁ → Bound 2 L₂ → Bound 3 L₃ → Bound 4 L₄ → Bound 5 L₅ → PT.∥ Whole ∥₁
      comparison b₀ b₁ b₂ b₃ b₄ b₅ = PT.rec PT.squash₁
        (λ { (h , at-base) → PT.map (λ ext → h , at-base , ext) (On.extend h b₅) })
        (Prefix.comparison b₀ b₁ b₂ b₃ b₄)
