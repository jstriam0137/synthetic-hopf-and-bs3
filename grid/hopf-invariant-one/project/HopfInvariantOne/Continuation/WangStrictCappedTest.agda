{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangStrictCappedTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Named
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Interval
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Capped
import HopfInvariantOne.Continuation.NamedSecondarySphericalCycle as Strict
import HopfInvariantOne.Continuation.WangCappedEvaluationDegree as Regrade
import HopfInvariantOne.Continuation.WangCappedSphereTop as Top
import HopfInvariantOne.Continuation.WangQuarticBarCycle as Quartic

module At (b w r : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    j = MP.twoPower (5 + r)
    i = Wang.At.target-degree r
    d = i + j
    m = 2 + (b + CF.twoPower (4 + r))
    a = 2 + m
    tower : Six.Window.SphereTower (suc b) w room
    tower = Tower.Window.At.first (suc b) w room 5 , tail
    early = Real.SixLayerRealization.earlyTower (Six.Window.Selected.actual (suc b) w room tower)
    module T = TowerSix early
    module B = Bar.In G.canonical d using (B; boundary)
    module V = Target.At b w room tail using (module Bar; from)
    module S = Shift.Window.Differential early m using (module TH)
    module Q = Quartic.At G.canonical r using (character)
    ε = PointedArrow.quotient T.i₃
    K : ℕ → Type₀
    K t = coHomRed (2 + t) ℤ/2 (PointedArrow.Cofiber T.i₃)
  module StrictLeft (hom : isHomogeneous (fiber∙ T.i₂)) where
    private module L = Interval.At T.i₂ T.i₁ hom (suc m)
    module On (x : πAb a (fiber∙ L.strict) .fst) where
      private module X = Strict.At.Strict.On b w room (4 + r) tail hom x using (cycle; absolute; exclude)
      module With (choice : V.Bar.Comparison) (ok : i ≤ w) (within : d ≤ w)
        (left : V.from choice r ok .fst (S.TH.class X.cycle) ≡ Wang.At.expected r)
        (β : N.Cohomology.Cycles j 0 .fst) (right : N.Cohomology.class j 0 β ≡ Named.class (5 + r))
        (h : ℕ) (small : w ≤ h) (restores : h + j ≡ b) where
        private
          module P = Capped.At.From b h j w restores room small G.canonical tower (β .fst) (β .snd) choice using (row3)
          module E = Regrade.At.From b w r room tail choice ok within X.cycle left β right h small restores
            using (degree; agrees)
          module Z = Top.At.From b w r room tail choice ok within X.cycle left β right h small restores
            using (test; module On)
        grade = E.degree
        read : K a → ℤ/2 .fst
        read u = Ev.Evaluation.evaluate ℤ/2 a u .fst (πAbMap a ε .fst X.absolute)
        module Test (z : B.B 4 .fst) (closed : B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd))
          (hit : Q.character .fst z ≡ true) where
          capped = subst K grade (P.row3 d within .fst z)
          abstract
            exclude : (u : K a) → read u ≡ fzero → read u ≡ read capped → ⊥
            exclude u vanishes agrees = X.exclude u (Z.test z) vanishes
              (agrees ∙ cong read (E.agrees grade z)) (Z.On.nonzero z closed hit)
