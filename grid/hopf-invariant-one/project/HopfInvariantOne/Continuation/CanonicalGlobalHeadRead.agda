{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalGlobalHeadRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Transport using (subst⁻)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.RightAxisTower as Axis
import HopfInvariantOne.Continuation.ComposeTowerSixMaps as Compose
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.CartesianOneLetterAmbient as Head
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.CanonicalSuspendedBarPair as Pair
import HopfInvariantOne.Continuation.CanonicalRightAxisCycleRead as Right
import HopfInvariantOne.Continuation.RegradedAxisVertexSlant as Vertex
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull

module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    p = b + (7 + suc c)
    u = suc p
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module A = Axis.At F.X G.X F.step G.step 0 0 using (Y; step; into; map)
    module I = Slot.At F.X G.X F.step G.step using (one; layer)
    module H = Head.At F.X G.X F.step G.step using (reads)
    module W = Window.At (suc b) (suc c) w fits fits′ using (module Into; room)
    module C = Pair.At b c w fits fits′ range s t using (grade)
    module R = Factor.At c w fits′ range t using (module With; Comparison)
    g : G.X 2 →∙ G.X 1
    g = G.step 1
    h : G.X 3 →∙ G.X 2
    h = G.step 2
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module V = W.Into s t tower using (OrientedExtension)
      module T = Rows.At p w W.room range tower using (Comparison; module From)
      module U = Right.At.Into b c w fits fits′ range s t tower using (module From)
      module TR = Real.SixLayerRealization (Six.Window.Selected.actual u w W.room tower) using (earlyTower)
      module Y = TowerSix TR.earlyTower using (i₁)
      module Whole = Pull.At A.Y A.step p w W.room range tower using (module Along)
    module From (e : V.OrientedExtension) (v : T.Comparison) (right : R.Comparison) (r : ℕ) (ok : r ≤ w) where
      private
        k = 4 + (c + r)
        q = 3 + k
        d = 5 + (u + r)
        grade : P + (2 + k) ≡ d
        grade = solveℕ!
        module S = Gen.Top P
        module N = Reps.At {ℓ-zero} (suc k)
        module M = TowerSixMap (e .fst) using (on₁; on₂; square₁)
        module MC = TowerSixMap (Compose.compose A.map (e .fst)) using (square₁)
        module J = Vertex.At.Into (5 + b) (3 + (c + r)) (F.step 0) h g (A.step 1)
          (A.into 1) (A.into 2) Y.i₁ M.on₂ M.on₁ (sym M.square₁) (sym MC.square₁) (I.one 0) using (module On)
        module Z = U.From e v right r ok using (module On)
        module B = Bar.In range r using (B)
        module Full = T.From v using (module V)
        module Source = Whole.Along (e .fst) v using (prefix)
        raw : B.B 1 .fst → coHomRed (suc d) ℤ/2 (I.layer 1 0 0)
        raw a = (Source.prefix .snd .snd .snd .snd .fst) r ok .fst a
      module On (x : πAb k (fiber∙ g) .fst) (z : πAb k (G.X 3) .fst)
        (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k h .fst z) (ghost : Kills h (2 + k))
        (y : S₊∙ q →∙ PointedArrow.Cofiber g) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
        private
          module E = J.On x z lifted ghost y rep d grade (C.grade r)
          module L = Z.On x z lifted ghost y rep
        abstract
          agrees : (a : B.B 1 .fst) →
            S.read (E.augment (subst⁻ (λ n → coHomRed n ℤ/2 (I.layer 1 0 0)) (C.grade r) (raw a)))
            ≡ Gen.Top.read q (coHomFun∙ q y (R.With.unit right 1 r ok .fst a))
          agrees a = E.compares (H.reads ℤ/2 (P + q)) (Full.V.v1 r ok .fst a) ∙ L.agrees a
