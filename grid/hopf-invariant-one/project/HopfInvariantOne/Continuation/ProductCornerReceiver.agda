{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductCornerReceiver where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Continuation.ProductCornerWindow as Corner
import HopfInvariantOne.Continuation.ProductShiftedGrid as Shift

module At {ℓ : Level} (X Y : ℕ → Pointed ℓ)
  (f : (i : ℕ) → X (suc i) →∙ X i) (g : (j : ℕ) → Y (suc j) →∙ Y j) where
  grid = Smash.smashGrid X Y f g
  later = Smash.smashGrid X (λ j → Y (suc j)) f (λ j → g (suc j))
  same-grid : Shift.At.shifted grid ≡ later
  same-grid = refl
  module Both = Corner.At grid
  private
    module S = Stair.Construction later
    module W = Vertical.Construction later
  source : TowerSix ℓ
  source = record { X₀ = Both.C 1 ; X₁ = S.Stair 0 1 0 ; X₂ = S.Stair 1 1 0 ; X₃ = S.Stair 2 1 0 ;
    X₄ = S.Stair 3 1 0 ; X₅ = S.Stair 4 1 0 ; i₀ = Both.prior ;
    i₁ = W.step 0 1 0 ; i₂ = W.step 1 1 0 ; i₃ = W.step 2 1 0 ; i₄ = W.step 3 1 0 }
  window : TowerSixMap source Both.global-late
  window = Both.window
