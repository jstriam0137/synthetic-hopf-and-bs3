{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FourthBarSphericalClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.BarCycleLeftCocycle as Lift
import HopfInvariantOne.Continuation.SphericalClosedRegrade as Align
import HopfInvariantOne.Continuation.NativeLeftCocycleTest as Test

module At (b w : ℕ) (fits : w ≤ suc b) (range : Grading.Cutoffs)
  (tower : Six.Window.SphereTower (suc b) w fits) where
  private
    module S = Six.Window.Selected (suc b) w fits tower using (actual)
    module U = Real.SixLayerRealization S.actual using (lateTower)
    module T = Rows.At b w fits range tower using (Comparison; module From)
    Closed = Test.Window.Test.SphericallyClosed U.lateTower
    H : ℕ → Type₀
    H d = coHomRed d ℤ/2 (PointedArrow.Cofiber (TowerSix.i₃ U.lateTower))
  module From (choice : T.Comparison) (d : ℕ) (within : d ≤ w) where
    private
      module V = T.From.V choice using (v4)
      module B = Bar.In range d using (B; boundary)
      module L = Lift.At.On.From b w fits range tower choice d within using (module Cycle)
    abstract
      closed : (z : B.B 4 .fst) (cycle : B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd))
        (k : ℕ) (e : 4 + (b + d) ≡ 4 + k) → Closed k (subst H e (V.v4 d within .fst z))
      closed z cycle k e = Align.At.preserves U.lateTower e (V.v4 d within .fst z)
        (subst (Closed (b + d)) (L.Cycle.test-computes z cycle) (L.Cycle.closed z cycle))
