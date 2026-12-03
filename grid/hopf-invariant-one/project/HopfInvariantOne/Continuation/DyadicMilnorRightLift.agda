{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicMilnorRightLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Generator
import HopfInvariantOne.Algebra.MilnorCoassociativity as Degree
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalDyadicInjectiveSource as Named
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Coeff
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Continuation.DyadicSphericalOneCochain as Dyadic
import HopfInvariantOne.Continuation.NativeFirstMilnorCycle as Read
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    u = suc b
    range = G.canonical
    tower : Six.Window.SphereTower u w room
    tower = Sphere.Window.At.first u w room 5 , tail
    module S = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization S.actual
    module V = Named.Window b w room tail
    module L = Lift.At R.earlyTower
    ε = TowerSix.i₁ R.earlyTower
    X = PointedArrow.Cofiber ε
  module From (choice : V.Selected.Comparison) (j : ℕ) (ok : CF.twoPower j ≤ w) where
    private
      t = MP.twoPower j
      n = 2 + (b + t)
      m = 2 + (b + CF.twoPower j)
      q = 5 + n
      within : t ≤ w
      within = subst (_≤ w) (sym (Degree.twoPower-agrees j)) ok
      eq : n ≡ m
      eq = cong (λ z → 2 + (b + z)) (Degree.twoPower-agrees j)
      module A = Rows.Window.On.Chosen b w room range tower choice
      module F = Read.At.From b w room range tower choice t within
    module On (x : L.Cycles m) where
      module C = Dyadic.At.From.On b w room tail choice j ok x
      open C public using (β; named)
      aligned : L.Cycles n
      aligned = subst L.Cycles (sym eq) x
      private
        χ = G.In.At.comparison range 1 t .fst .fst (β .fst)
      module SphereMap (y : Top.Top.S q →∙ X)
        (rep : Reps.At.cl (3 + n) y ≡ D.relative-to-cofiber (2 + n) ε .fst (aligned .fst)) where
        abstract
          character : (bnd : t ≤ w) (z : Bar.In.B range t 1 .fst) → χ .fst z ≡
            binary .fst .fst (Top.Top.read q (coHomFun∙ q y (A.v1 t bnd .fst z)))
          character bnd z = F.On.evaluates aligned z ∙ cong (binary .fst .fst)
            (cong (Ev.Evaluation.evaluate ℤ/2 (3 + n) row .fst) (sym rep)
              ∙ Coeff.At.evaluate (3 + n) y row
              ∙ cong (λ a → Top.Top.read q (coHomFun∙ q y (A.v1 t a .fst z))) (isProp≤ within bnd))
            where
            row : coHomRed q ℤ/2 X
            row = A.v1 t within .fst z
      module FromLift (σ : L.Lift m x) where
        module Transport = L.Along (sym eq) x σ
        module Chosen = L.Fields n aligned Transport.moved
        module AtSphere = SphereMap Chosen.sphere Chosen.represents
        open AtSphere public using (character)
