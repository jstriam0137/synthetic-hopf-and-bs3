{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DyadicSphericalOneCochain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorBigraded as N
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
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Coeff
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.NativeFirstMilnorCycle as Read
import HopfInvariantOne.Continuation.PairingGradeTransport as Pair

module At (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    u = suc b
    range = G.canonical
    tower : Six.Window.SphereTower u w room
    tower = Sphere.Window.At.first u w room 5 , tail
    module S = Six.Window.Selected u w room tower
    module R = Real.SixLayerRealization S.actual
    module V = Named.Window b w room tail
    module F = First.Window.On b w room range tower
    module W (d : ℕ) = Shift.Window R.earlyTower d
    module Z (d : ℕ) = H.Construction (W.source d)
    Cycles : ℕ → Type₀
    Cycles d = Z.Cycles d .fst
    ε = TowerSix.i₁ R.earlyTower
    X = PointedArrow.Cofiber ε
    Coh : ℕ → Type₀
    Coh d = coHomRed (5 + d) ℤ/2 X
    module P = Pair.At Coh Cycles (ℤ/2 .fst)
      (λ d v x → D.relative-evaluation (2 + d) ε v .fst (x .fst))
  module From (choice : V.Selected.Comparison) (j : ℕ) (ok : CF.twoPower j ≤ w) where
    private
      t = MP.twoPower j
      within : t ≤ w
      within = subst (_≤ w) (sym (Degree.twoPower-agrees j)) ok
      n = 2 + (b + t)
      m = 2 + (b + CF.twoPower j)
      eq : n ≡ m
      eq = cong (λ z → 2 + (b + z)) (Degree.twoPower-agrees j)
      module A = Rows.Window.On.Chosen b w room range tower choice
      module Q = N.Cohomology t 0
      module Chosen = V.From choice j ok
      module Gen = Source.Window.In.Actual b w room j ok tail
      module T = Read.At.From b w room range tower choice t within
      Maps : ℕ → Type₀
      Maps d = AbGroupHom (Z.Homology d) (N.CohomologyPositive t 0)
      read : Maps n
      read = F.Chosen.read choice t within
      read-at : ∀ {d} (p : n ≡ d) (x : Cycles d) →
        subst Maps p read .fst (Z.class d x) ≡ read .fst (Z.class n (subst Cycles (sym p) x))
      read-at = J (λ d p → (x : Cycles d) → subst Maps p read .fst (Z.class d x) ≡
          read .fst (Z.class n (subst Cycles (sym p) x)))
        (λ x → cong (λ h → h .fst (Z.class n x)) (substRefl {B = Maps} read)
          ∙ cong (λ y → read .fst (Z.class n y)) (sym (substRefl {B = Cycles} x)))
    module On (x : Z.Cycles m .fst) where
      private
        x₀ : Cycles n
        x₀ = subst Cycles (sym eq) x
        module U = T.On x₀
      β : Q.Cycles .fst
      β = U.cycle
      row : Bar.In.B range t 1 .fst → Coh m
      row z = subst Coh eq (A.v1 t within .fst z)
      abstract
        named : Z.class m x ≡ Gen.generator → Q.class β ≡ Generator.class j
        named is-generator = sym (read-at eq x ∙ U.native) ∙ cong (Chosen.read .fst) is-generator ∙ Chosen.named
        relative : (z : Bar.In.B range t 1 .fst) → G.In.At.comparison range 1 t .fst .fst (β .fst) .fst z ≡
          binary .fst .fst (D.relative-evaluation (2 + m) ε (row z) .fst (x .fst))
        relative z = U.evaluates z ∙ sym (cong (binary .fst .fst) (P.natural eq (A.v1 t within .fst z) x))
        spherical : (y : Top.Top.S (5 + m) →∙ X) →
          Reps.At.cl (3 + m) y ≡ D.relative-to-cofiber (2 + m) ε .fst (x .fst) →
          (z : Bar.In.B range t 1 .fst) → G.In.At.comparison range 1 t .fst .fst (β .fst) .fst z ≡
          binary .fst .fst (Top.Top.read (5 + m) (coHomFun∙ (5 + m) y (row z)))
        spherical y represents z = relative z ∙ cong (binary .fst .fst)
          (cong (Ev.Evaluation.evaluate ℤ/2 (3 + m) (row z) .fst) (sym represents)
            ∙ Coeff.At.evaluate (3 + m) y (row z))
