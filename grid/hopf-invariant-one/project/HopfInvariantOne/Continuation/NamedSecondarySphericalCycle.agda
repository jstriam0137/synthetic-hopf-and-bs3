{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NamedSecondarySphericalCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Named
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteDyadicValueDegreeIndependence as Earlier
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Interval
import HopfInvariantOne.Continuation.SphericalLeftSecondaryValue as Read

module At (b w : ℕ) (room : w ≤ suc b) (j : ℕ) (tail : Named.Window.Continuation b w room) where
  private
    tower : Six.Window.SphereTower (suc b) w room
    tower = Tower.Window.At.first (suc b) w room 5 , tail
    early = Real.SixLayerRealization.earlyTower (Six.Window.Selected.actual (suc b) w room tower)
    module T = TowerSix early
    m = 2 + (b + CF.twoPower j)
    a = 2 + m
    module S = Shift.Window.Differential early m
    module A = Earlier.At b w room j tail
    module N (inside : CF.twoPower j ≤ w) = Named.Window.In.Actual b w room j inside tail using (generator)
    ε = PointedArrow.quotient T.i₃
  module Strict (hom : isHomogeneous (fiber∙ T.i₂)) where
    private module L = Interval.At T.i₂ T.i₁ hom (suc m)
    module On (x : πAb a (fiber∙ L.strict) .fst) where
      open Read.At.On early m hom x public using (absolute; cycle; reads)
      module From (s : S.SH.Cycles .fst) (p : πAbMap a L.read .fst x ≡ s .fst)
        (inside : CF.twoPower j ≤ w) (named : S.SH.class s ≡ N.generator inside) where
        abstract
          represents : (bound : CF.twoPower j ≤ w) → S.TH.class cycle ≡ A.value bound
          represents bound = sym (Read.At.On.represents early m hom x s p)
            ∙ cong S.d2 named ∙ A.independent inside bound
      abstract
        exclude : (u v : coHomRed (4 + m) ℤ/2 (PointedArrow.Cofiber T.i₃)) →
          Ev.Evaluation.evaluate ℤ/2 a u .fst (πAbMap a ε .fst absolute) ≡ fzero →
          Ev.Evaluation.evaluate ℤ/2 a u .fst (πAbMap a ε .fst absolute)
            ≡ Ev.Evaluation.evaluate ℤ/2 a v .fst (πAbMap a ε .fst absolute) →
          binary .fst .fst (D.relative-evaluation (suc m) T.i₃ v .fst (cycle .fst)) ≡ true → ⊥
        exclude u v vanishes agrees detects = true≢false
          (sym detects ∙ cong (binary .fst .fst) (sym (reads v) ∙ sym agrees ∙ vanishes))
