{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangTargetInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Milnor
import HopfInvariantOne.Geometry.FiniteThirdMilnorReadInjection as Third
import HopfInvariantOne.Geometry.WangTargetInjectiveTransfer as Regrade
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    module T = Target.At b w room tail
    module U = Regrade.At b w room tail
    tower : Stage.Window.Tower (suc b) w room 6 (S₊∙ (Build.Window.a (suc b) w room 6))
    tower = Sphere.Window.At.first (suc b) w room 5 , tail

  injective : (choice : T.Bar.Comparison) (a : ℕ) (ok : Wang.At.target-degree a ≤ w) →
    isInjective (T.from choice a ok)
  injective choice a ok = U.For.transfer choice a ok
    (Third.Window.On.Chosen.injective b w room Milnor.canonical tower choice
      (Wang.At.target-degree a) ok)
