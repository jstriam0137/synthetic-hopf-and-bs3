{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangMilnorTargetFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.MilnorProjection as M
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Geometry.FiniteThirdShiftedWindow as Third
import HopfInvariantOne.Algebra.WangThirdReaderRegrade as Regrade
import HopfInvariantOne.Geometry.SixForwardBarRows as B
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Actual
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Window
import HopfInvariantOne.Comparison.Homology as H

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    tower : Stage.Window.Tower (suc b) w room 6 (S₊∙ (Build.Window.a (suc b) w room 6))
    tower = Sphere.Window.At.first (suc b) w room 5 , tail
    module W = Third.At b w room G.canonical tower using (Target; module From)
  module Bar = B.Window.On.Comparison b w room G.canonical tower using (Comparison; comparison)
  Target : ℕ → AbGroup ℓ-zero
  Target a = W.Target (2 + (b + P.twoPower (4 + a)))
  Family = (a : ℕ) → Wang.At.target-degree a ≤ w → AbGroupHom (Target a) (Wang.At.Target a)
  from : Bar.Comparison → Family
  from choice a ok = Regrade.At.move b a W.Target (Wang.At.Target a)
    (W.From.read choice (suc (M.twoPower (4 + a))) ok)
  readers : PT.∥ Family ∥₁
  readers = PT.map from Bar.comparison
