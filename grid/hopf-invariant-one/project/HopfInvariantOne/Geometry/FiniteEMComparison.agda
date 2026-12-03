{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMComparison where

-- Six dependent, finite, geometric lifting steps.  The resulting whole
-- tower map exists merely; no global or countable choice is used.
-- The vanishing hypotheses refer to actual reduced cohomology classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.FiniteEMTowerSix
open import HopfInvariantOne.Geometry.FiniteEMLifting
open import HopfInvariantOne.Geometry.TowerSecondaryWindow

private
  variable
    ℓ : Level
    A B : Type ℓ

  infixl 0 _>>=_
  _>>=_ : PT.∥ A ∥₁ → (A → PT.∥ B ∥₁) → PT.∥ B ∥₁
  x >>= f = PT.rec PT.squash₁ f x

-- This contains only the maps and their complete pointed squares.  The
-- induced natural map on homotopy LES/windows is a separate construction.
record TowerSixMap (first second : TowerSix ℓ) : Type ℓ where
  private
    module F = TowerSix first
    module G = TowerSix second
  field
    on₀ : F.X₀ →∙ G.X₀
    on₁ : F.X₁ →∙ G.X₁
    on₂ : F.X₂ →∙ G.X₂
    on₃ : F.X₃ →∙ G.X₃
    on₄ : F.X₄ →∙ G.X₄
    on₅ : F.X₅ →∙ G.X₅
    square₀ : G.i₀ ∘∙ on₁ ≡ on₀ ∘∙ F.i₀
    square₁ : G.i₁ ∘∙ on₂ ≡ on₁ ∘∙ F.i₁
    square₂ : G.i₂ ∘∙ on₃ ≡ on₂ ∘∙ F.i₂
    square₃ : G.i₃ ∘∙ on₄ ≡ on₃ ∘∙ F.i₃
    square₄ : G.i₄ ∘∙ on₅ ≡ on₄ ∘∙ F.i₄

RestrictionsZero : {S Snext : Pointed₀}
  → Snext →∙ S → EMCoordinates → Type₀
RestrictionsZero {S = S} source-step L =
  (j : Fin (EMCoordinates.count L))
  (v : S →∙ EM∙ ℤ/2 (EMCoordinates.degree L j))
  → ST.∣ v ∘∙ source-step ∣₂ ≡ 0ₕ∙ (EMCoordinates.degree L j)

module Comparison {S₀ T₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ L₅ M₀ M₁ M₂ M₃ M₄ M₅ : EMCoordinates}
  (source : SixLayerRealization S₀ L₀ L₁ L₂ L₃ L₄ L₅)
  (target : SixLayerRealization T₀ M₀ M₁ M₂ M₃ M₄ M₅)
  (base-map : S₀ →∙ T₀) where

  module S = SixLayerRealization source
  module T = SixLayerRealization target

  record StagewiseZero : Type₀ where
    field
      zero₀ : RestrictionsZero S.First.S₀.projection M₀
      zero₁ : RestrictionsZero S.First.S₁.projection M₁
      zero₂ : RestrictionsZero S.First.S₂.projection M₂
      zero₃ : RestrictionsZero S.First.S₃.projection M₃
      zero₄ : RestrictionsZero S.First.S₄.projection M₄
      zero₅ : RestrictionsZero S.S₅.projection M₅

  record TowerMap : Type₀ where
    field
      on₁ : S.X₁ →∙ T.X₁
      on₂ : S.X₂ →∙ T.X₂
      on₃ : S.X₃ →∙ T.X₃
      on₄ : S.X₄ →∙ T.X₄
      on₅ : S.X₅ →∙ T.X₅
      on₆ : S.X₆ →∙ T.X₆
      square₀ : T.First.S₀.projection ∘∙ on₁
        ≡ base-map ∘∙ S.First.S₀.projection
      square₁ : T.First.S₁.projection ∘∙ on₂
        ≡ on₁ ∘∙ S.First.S₁.projection
      square₂ : T.First.S₂.projection ∘∙ on₃
        ≡ on₂ ∘∙ S.First.S₂.projection
      square₃ : T.First.S₃.projection ∘∙ on₄
        ≡ on₃ ∘∙ S.First.S₃.projection
      square₄ : T.First.S₄.projection ∘∙ on₅
        ≡ on₄ ∘∙ S.First.S₄.projection
      square₅ : T.S₅.projection ∘∙ on₆ ≡ on₅ ∘∙ S.S₅.projection

    early-map : TowerSixMap S.earlyTower T.earlyTower
    TowerSixMap.on₀ early-map = base-map
    TowerSixMap.on₁ early-map = on₁
    TowerSixMap.on₂ early-map = on₂
    TowerSixMap.on₃ early-map = on₃
    TowerSixMap.on₄ early-map = on₄
    TowerSixMap.on₅ early-map = on₅
    TowerSixMap.square₀ early-map = square₀
    TowerSixMap.square₁ early-map = square₁
    TowerSixMap.square₂ early-map = square₂
    TowerSixMap.square₃ early-map = square₃
    TowerSixMap.square₄ early-map = square₄

    late-map : TowerSixMap S.lateTower T.lateTower
    TowerSixMap.on₀ late-map = on₁
    TowerSixMap.on₁ late-map = on₂
    TowerSixMap.on₂ late-map = on₃
    TowerSixMap.on₃ late-map = on₄
    TowerSixMap.on₄ late-map = on₅
    TowerSixMap.on₅ late-map = on₆
    TowerSixMap.square₀ late-map = square₁
    TowerSixMap.square₁ late-map = square₂
    TowerSixMap.square₂ late-map = square₃
    TowerSixMap.square₃ late-map = square₄
    TowerSixMap.square₄ late-map = square₅

  merely-tower-map : StagewiseZero → PT.∥ TowerMap ∥₁
  merely-tower-map z =
    StageComparison.merely-comparison-step S.First.S₀.projection
      T.First.observations₀ base-map (StagewiseZero.zero₀ z) >>= λ { (u₁ , s₀) →
    StageComparison.merely-comparison-step S.First.S₁.projection
      T.First.observations₁ u₁ (StagewiseZero.zero₁ z) >>= λ { (u₂ , s₁) →
    StageComparison.merely-comparison-step S.First.S₂.projection
      T.First.observations₂ u₂ (StagewiseZero.zero₂ z) >>= λ { (u₃ , s₂) →
    StageComparison.merely-comparison-step S.First.S₃.projection
      T.First.observations₃ u₃ (StagewiseZero.zero₃ z) >>= λ { (u₄ , s₃) →
    StageComparison.merely-comparison-step S.First.S₄.projection
      T.First.observations₄ u₄ (StagewiseZero.zero₄ z) >>= λ { (u₅ , s₄) →
    StageComparison.merely-comparison-step S.S₅.projection
      T.observations₅ u₅ (StagewiseZero.zero₅ z) >>= λ { (u₆ , s₅) →
    PT.∣ record
      { on₁ = u₁ ; on₂ = u₂ ; on₃ = u₃ ; on₄ = u₄ ; on₅ = u₅ ; on₆ = u₆
      ; square₀ = s₀ ; square₁ = s₁ ; square₂ = s₂
      ; square₃ = s₃ ; square₄ = s₄ ; square₅ = s₅ } ∣₁
    } } } } } }
