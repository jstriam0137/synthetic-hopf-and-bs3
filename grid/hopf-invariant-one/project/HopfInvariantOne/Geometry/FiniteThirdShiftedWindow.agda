{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteThirdShiftedWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Actual
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Window
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Geometry.SixForwardBarRows as B
import HopfInvariantOne.Comparison.Homology as H

module At (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs)
  (tower : Stage.Window.Tower (suc b) w room 6 (S₊∙ (Build.Window.a (suc b) w room 6))) where
  private
    module T = Actual.SixLayerRealization (Six.Window.Selected.actual (suc b) w room tower) using (earlyTower)
    module W (d : ℕ) = Window.Window T.earlyTower d using (target)
    module C = Third.Window.On b w room range tower using (Page; module Chosen)
  Target : ℕ → AbGroup ℓ-zero
  Target d = H.Construction.Homology (W.target d)
  abstract
    page : (t : ℕ) → C.Page t ≡ Target (suc b + t)
    page t = refl
    page-computes : (t : ℕ) → page t ≡ refl
    page-computes t = refl
  module From (choice : B.Window.On.Comparison.Comparison b w room range tower) where
    read : (t : ℕ) → t ≤ w → AbGroupHom (Target (suc b + t)) (BG.CohomologyPositive t 2)
    read t ok = subst (λ X → AbGroupHom X (BG.CohomologyPositive t 2)) (page t) (C.Chosen.read choice t ok)
