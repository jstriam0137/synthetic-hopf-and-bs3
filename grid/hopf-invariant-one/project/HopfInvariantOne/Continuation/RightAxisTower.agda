{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.RightAxisTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Geometry.Staircase as Stair

module Five (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s) where
  early : TowerSix ℓ-zero
  early = record { X₀ = X 0 ; X₁ = X 1 ; X₂ = X 2 ; X₃ = X 3 ; X₄ = X 4 ; X₅ = X 5 ;
    i₀ = i 0 ; i₁ = i 1 ; i₂ = i 2 ; i₃ = i 3 ; i₄ = i 4 }

module At (F G : ℕ → Pointed₀) (f : (s : ℕ) → F (suc s) →∙ F s)
  (g : (s : ℕ) → G (suc s) →∙ G s) (i j : ℕ) where
  private
    grid = Grid.smashGrid F G f g
    module S = Stair.Construction grid
    module V = Vertical.Construction grid
  X Y : ℕ → Pointed₀
  X n = F i ⋀∙ G (n + j)
  Y n = S.Stair n i j
  axis : (n : ℕ) → X (suc n) →∙ X n
  axis n = idfun∙ (F i) ⋀→∙ g (n + j)
  step : (n : ℕ) → Y (suc n) →∙ Y n
  step n = V.step n i j
  into : (n : ℕ) → X n →∙ Y n
  into n = S.first n i j
  square : (n : ℕ) → step n ∘∙ into (suc n) ≡ into n ∘∙ axis n
  square n = V.step-first n i j
  module Source = Five X axis
  module Target = Five Y step
  map : TowerSixMap Source.early Target.early
  map = record { on₀ = into 0 ; on₁ = into 1 ; on₂ = into 2 ; on₃ = into 3 ; on₄ = into 4 ; on₅ = into 5 ;
    square₀ = square 0 ; square₁ = square 1 ; square₂ = square 2 ; square₃ = square 3 ; square₄ = square 4 }
