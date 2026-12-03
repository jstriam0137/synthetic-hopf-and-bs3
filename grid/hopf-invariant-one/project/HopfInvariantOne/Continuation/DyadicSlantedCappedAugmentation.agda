{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicSlantedCappedAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.DyadicMilnorRightLift as Right
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SlantedCappedAugmentation as Aug
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift

module At (b c w h j : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + MP.twoPower j ≡ b)
  (small : w ≤ h) (s : Canonical.Factor.Continuation (suc b) w fits)
  (t : Canonical.Factor.Continuation (suc c) w fits′) (within : CF.twoPower j ≤ w) where
  private
    degree = MP.twoPower j
    m = 2 + (c + CF.twoPower j)
    p = b + (7 + suc c)
    u = suc p
    range = G.canonical
    RT : Six.Window.SphereTower (suc c) w fits′
    RT = Tower.Window.At.first (suc c) w fits′ 5 , t
    module S = Six.Window.Selected (suc c) w fits′ RT using (actual)
    module E = Real.SixLayerRealization S.actual using (earlyTower)
    module L = Lift.At E.earlyTower using (Cycles; Lift)
    module R = Factor.At c w fits′ range t using (Comparison)
    module Left = Factor.At b w fits range s using (Comparison)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
  module RightCycle (right : R.Comparison) (x : L.Cycles m) (σ : L.Lift m x) where
    private
      module D = Right.At.From.On c w fits′ t right j within x using (β; aligned; module FromLift)
      module F = D.FromLift σ using (module Chosen; character)
      module A = Aug.At b c w h degree fits fits′ restores small range s t D.β using (module Into)
    module Into (tower : Six.Window.SphereTower u w W.room) where
      private
        module N = W.Into s t tower using (OrientedExtension)
        module S₀ = Rows.At p w W.room range tower using (Comparison)
      module From (e : N.OrientedExtension) (v : S₀.Comparison) (left : Left.Comparison) where
        private
          module Head = A.Into.From tower e v right left (D.aligned .fst) F.Chosen.stage F.Chosen.projected
            F.Chosen.ghost F.Chosen.sphere F.Chosen.represents using (agrees)
        agrees = Head.agrees F.character
