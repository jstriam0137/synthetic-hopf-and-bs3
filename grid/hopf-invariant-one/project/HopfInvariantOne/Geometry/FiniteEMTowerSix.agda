{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMTowerSix where

-- The six fiber stages F₆ → ... → F₀ required in audit §0.  These are
-- actual finite EM-coordinate fiber towers.  A free Steenrod-resolution
-- interpretation is deliberately not included in the input or conclusion.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.TowerSecondaryWindow

record SixLayerRealization (X₀ : Pointed₀)
  (L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates) : Type₀ where
  field
    firstFive : Realization X₀ L₀ L₁ L₂ L₃ L₄
  module First = Realization firstFive
  open First using (X₁; X₂; X₃; X₄; X₅) public
  field
    observations₅ : Observations X₅ L₅
  module S₅ = Stage observations₅
  X₆ = S₅.next

  -- The two complete five-arrow windows carried by six fiber stages.
  earlyTower : TowerSix ℓ-zero
  earlyTower = First.tower

  lateTower : TowerSix ℓ-zero
  TowerSix.X₀ lateTower = X₁
  TowerSix.X₁ lateTower = X₂
  TowerSix.X₂ lateTower = X₃
  TowerSix.X₃ lateTower = X₄
  TowerSix.X₄ lateTower = X₅
  TowerSix.X₅ lateTower = X₆
  TowerSix.i₀ lateTower = First.S₁.projection
  TowerSix.i₁ lateTower = First.S₂.projection
  TowerSix.i₂ lateTower = First.S₃.projection
  TowerSix.i₃ lateTower = First.S₄.projection
  TowerSix.i₄ lateTower = S₅.projection

  module EarlyWindow (n : ℕ) = Window earlyTower n
  module LateWindow (n : ℕ) = Window lateTower n
