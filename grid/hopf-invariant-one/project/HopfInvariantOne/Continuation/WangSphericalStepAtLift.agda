{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangSphericalStepAtLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Interval
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Capped
import HopfInvariantOne.Continuation.DyadicMilnorRightLift as Right
import HopfInvariantOne.Continuation.DyadicSphericalRowComparison as RowsAgree
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.MilnorFourthSlotVanishing as Vanish
import HopfInvariantOne.Continuation.NamedSecondarySphericalCycle as Left
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.SphereStageHomogeneity as Hom
import HopfInvariantOne.Continuation.SphereThirdStageGhost as Ghost
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift
import HopfInvariantOne.Continuation.WangFourthSlotDegree as Total
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic
import HopfInvariantOne.Continuation.WangStrictCappedTest as Pair

module At (b w r : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    j = 5 + r
    t = MP.twoPower j
    i = Wang.At.target-degree r
    d = i + t
    l = 2 + (b + CF.twoPower (4 + r))
    m = 2 + (b + CF.twoPower j)
    a = 2 + l
    q = 2 + m
    p = b + (7 + suc b)
    tower : Six.Window.SphereTower (suc b) w room
    tower = Tower.Window.At.first (suc b) w room 5 , tail
    module E = Real.SixLayerRealization (Six.Window.Selected.actual (suc b) w room tower) using (earlyTower; firstFive)
    module T = TowerSix E.earlyTower
    K : ℕ → Type₀
    K n = coHomRed (2 + n) ℤ/2 (PointedArrow.Cofiber T.i₃)
    module H = Hom.At E.firstFive using (first; second)
    module I (n : ℕ) = Interval.At T.i₂ T.i₁ H.second (suc n) using (strict; read)
    module V = Target.At b w room tail using (module Bar; from)
    module S = Shift.Window.Differential E.earlyTower l using (module TH)
    module R = Shift.Window.Differential E.earlyTower m using (module SH)
    module W = Window.At (suc b) (suc b) w room room using (room; module Into)
    module L = Lift.At E.earlyTower using (Cycles; Lift)
    module B = Bar.In G.canonical d using (B; boundary)
    module Q = Quartic.At G.canonical r using (character)
  module On (choice : V.Bar.Comparison) (ok : i ≤ w) (within : d ≤ w)
    (right-bound : CF.twoPower j ≤ w) (ghost-bound : suc (CF.twoPower j) ≤ w)
    (h : ℕ) (small : w ≤ h) (restores : h + t ≡ b) where
    private
      module D = Source.Window.In.Actual b w room j right-bound tail using (generator)
      module A = Right.At.From b w room tail choice j right-bound using (module On)
      module RC = RowsAgree.At b b w h j room room restores small tail tail right-bound using (module RightCycle)
      ghost = Ghost.At.kills b w room tower (CF.twoPower j) ghost-bound
    module Into (target : Six.Window.SphereTower (suc p) w W.room) where
      private
        module N = W.Into tail tail target using (OrientedExtension)
        module Bₜ = Rows.At p w W.room G.canonical target using (Comparison)
      module From (e : N.OrientedExtension) (v : Bₜ.Comparison)
        (x : πAb a (fiber∙ (I.strict l)) .fst) (y : πAb q (fiber∙ (I.strict m)) .fst) (z₄ : πAb q T.X₄ .fst)
        (lifted : πAbMap q (Fiber.projection (I.strict m)) .fst y ≡ πAbMap q T.i₃ .fst z₄)
        (s : L.Cycles m) (read : πAbMap q (I.read m) .fst y ≡ s .fst)
        (named : R.SH.class s ≡ D.generator) (σ : L.Lift m s) where
        private
          module X = Left.At.Strict.On b w room (4 + r) tail H.second x using (cycle; absolute)
          module Y = A.On s using (β; named; module FromLift)
          module Co = Capped.At b h t w restores room small G.canonical tower (Y.β .fst) (Y.β .snd) using (ample)
          module N₀ = Vanish.At.Into b b w h j room room Co.ample G.canonical tail tail target using (module From)
          module Z = Slanted.At.Into.From b b w h t room room restores Co.ample G.canonical tail tail target e v
            (Y.FromLift.Chosen.sphere σ) using (v₃)
          module M = RC.RightCycle.Into.From choice s σ target e v choice using (module On)
        module NamedLeft (previous : V.from choice r ok .fst (S.TH.class X.cycle) ≡ Wang.At.expected r) where
          private
            module P = Pair.At.StrictLeft.On.With b w r room tail H.second x choice ok within previous Y.β (Y.named named)
              h small restores using (grade; module Test)
          module Test (z : B.B 4 .fst) (closed : B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd))
            (hit : Q.character .fst z ≡ true) where
            private
              module U = N₀.From.Of e v d within z closed a P.grade (Total.native-test b b r)
                s σ restores H.second H.first x y z₄ read lifted ghost using (Zero; vanishes)
              module A₀ = M.On d within a P.grade X.absolute z closed using (agrees)
              module End = P.Test z closed hit using (exclude)
            open U public using (Zero)
            abstract
              exclude : Zero → ⊥
              exclude native-zero = End.exclude (subst K P.grade (Z.v₃ d within .fst z))
                (U.vanishes native-zero) A₀.agrees
