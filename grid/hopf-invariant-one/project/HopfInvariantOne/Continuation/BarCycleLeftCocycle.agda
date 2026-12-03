{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BarCycleLeftCocycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.EvaluationOperations as Operations
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.NativeLeftCocycleTest as Test
import HopfInvariantOne.Continuation.SphericalReducedBarCycle as Reduced

private
  spherical : {X : Pointed₀} (i : ℕ) → πAb i X .fst → Full.Forms.G X (2 + i) .fst
  spherical i x .fst = Linear.Pairing.evaluate-cohom-hom i x
  spherical i x .snd = funExt λ { (d , ne , op , v) →
    Operations.Evaluation.different-degree-operation-zero i d ne op v x }

module At (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X = S₊∙ (Build.Window.a (suc b) w room 6)
    module C = Chain.Window (suc b) w room range using (module Row)
  module On (tower : T.Tower 6 X) where
    private
      module V = Rows.Window.On b w room range tower using (module Comparison; module Chosen)
      module R = Real.SixLayerRealization (Six.Window.Selected.actual (suc b) w room tower) using (lateTower)
      module U = TowerSix R.lateTower using (i₂; i₃)
      module Low = C.Row (tower .snd .snd .snd .fst) using (k; ample; Z; module In)
      module High = C.Row (tower .snd .snd .snd .snd .fst) using (module In)
    module From (choice : V.Comparison.Comparison) (t : ℕ) (within : t ≤ w) where
      private
        n = b + t
        module B = Bar.In range t
        module A = V.Chosen choice using (v3; v4; law3)
        module E = High.In.In 4 A.v4 t within using (extension; on-unit)
        module Z = Reduced.At.From range 3 Low.k w Low.ample Low.Z A.v3 t within using (zero)

      module Cycle (z : B.B 4 .fst) (cycle : B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd)) where
        private word = B.unit-leading 4 .fst z
        test : coHomRed (4 + n) ℤ/2 (PointedArrow.Cofiber U.i₃)
        test = E.extension .fst word
        test-computes : test ≡ A.v4 t within .fst z
        test-computes = E.on-unit z

        -- The reduced bar boundary vanishes. The extra leading face in
        -- the free resolution is a positive operation, killed on spheres.
        abstract
          closed : Test.Window.Test.SphericallyClosed R.lateTower n test
          closed a = cong (f .fst .fst) (A.law3 t within word)
            ∙ Z.zero f z cycle
            where
            f : Full.Forms.G Low.Z (5 + n) .fst
            f = spherical {X = Low.Z} (3 + n) (D.relative-to-cofiber (2 + n) U.i₂ .fst a)
