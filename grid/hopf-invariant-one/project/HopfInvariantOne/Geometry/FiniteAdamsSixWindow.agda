{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsSixWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Tower; Layer; sphere)
  module Selected {X : Pointed₀} (tower : T.Tower 6 X) where
    private
      module O₀ = T.Layer (tower .fst) using (L; obs)
      module O₁ = T.Layer (tower .snd .fst) using (L; obs)
      module O₂ = T.Layer (tower .snd .snd .fst) using (L; obs)
      module O₃ = T.Layer (tower .snd .snd .snd .fst) using (L; obs)
      module O₄ = T.Layer (tower .snd .snd .snd .snd .fst) using (L; obs)
      module O₅ = T.Layer (tower .snd .snd .snd .snd .snd .fst) using (L; obs)
    actual : SixLayerRealization X O₀.L O₁.L O₂.L O₃.L O₄.L O₅.L
    Realization.observations₀ (SixLayerRealization.firstFive actual) = O₀.obs
    Realization.observations₁ (SixLayerRealization.firstFive actual) = O₁.obs
    Realization.observations₂ (SixLayerRealization.firstFive actual) = O₂.obs
    Realization.observations₃ (SixLayerRealization.firstFive actual) = O₃.obs
    Realization.observations₄ (SixLayerRealization.firstFive actual) = O₄.obs
    SixLayerRealization.observations₅ actual = O₅.obs
  N = 7 + base
  SphereTower = T.Tower 6 (S₊∙ N)
  exists : PT.∥ SphereTower ∥₁
  exists = T.sphere 6
