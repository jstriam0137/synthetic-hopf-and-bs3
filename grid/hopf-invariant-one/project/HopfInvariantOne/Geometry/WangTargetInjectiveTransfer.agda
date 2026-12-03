{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangTargetInjectiveTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Algebra.MilnorProjection as P
import HopfInvariantOne.Algebra.ReaderSourceGroupTransport as GroupCast
import HopfInvariantOne.Algebra.WangThirdReaderRegrade as W
import HopfInvariantOne.Algebra.InjectiveReaderRegrading as DegreeCast
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Geometry.FiniteThirdShiftedWindow as Shift
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as F

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    tower : Stage.Window.Tower (suc b) w room 6 (S₊∙ (Build.Window.a (suc b) w room 6))
    tower = Sphere.Window.At.first (suc b) w room 5 , tail
    module E = F.At b w room tail using (module Bar; from)
    module S = Shift.At b w room G.canonical tower using (Target; page; module From)
  module For (choice : E.Bar.Comparison) (a : ℕ) (ok : Wang.At.target-degree a ≤ w) where
    private
      t = suc (P.twoPower (4 + a))
      module R = Third.Window.On.Chosen b w room G.canonical tower choice using (read)
      module C = W.At b a S.Target (Wang.At.Target a) using (move-computes)
      f = R.read t ok
      g = S.From.read choice t ok
    abstract
      transfer : isInjective f → isInjective (E.from choice a ok)
      transfer h = subst isInjective (sym (C.move-computes g))
        (DegreeCast.Source.injective S.Target (Wang.At.Target a) (W.align b a) g
          (GroupCast.At.injective (Wang.At.Target a) (S.page t) f h))
