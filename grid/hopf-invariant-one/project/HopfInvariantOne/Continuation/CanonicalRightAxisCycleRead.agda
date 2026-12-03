{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalRightAxisCycleRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.CanonicalSuspendedBarPair as Pair
import HopfInvariantOne.Continuation.RightAxisBarWindow as Original
import HopfInvariantOne.Continuation.CanonicalRightAxisRead as Axis
import HopfInvariantOne.Continuation.SphericalAxisCycle as Test
import HopfInvariantOne.Continuation.SphericalAxisIncoming as Boundary

module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    p = b + (7 + suc c)
    u = suc p
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
    module R = Factor.At c w fits′ range t using (Comparison; module With)
    module C = Pair.At b c w fits fits′ range s t using (grade)
    g : G.X 2 →∙ G.X 1
    g = G.step 1
    f : G.X 3 →∙ G.X 2
    f = G.step 2
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module V = W.Into s t tower using (OrientedExtension)
      module T = Rows.At p w W.room range tower using (Comparison)
      module O = Original.At.Into b c w fits fits′ range s t W.room tower using (module Along)
      module A = Axis.At.Into b c w fits fits′ range s t tower using (module From)
    module From (e : V.OrientedExtension) (v : T.Comparison) (right : R.Comparison) (r : ℕ) (ok : r ≤ w) where
      private
        k = 4 + (c + r)
        q = 3 + k
        d = 5 + (u + r)
        grade : P + (2 + k) ≡ d
        grade = solveℕ!
        module S = Gen.Top q
        module N = Reps.At {ℓ-zero} (suc k)
        module U = O.Along (e .fst) v using (row)
        module Z = A.From e v right using (module On)
        module B = Bar.In range r using (B)
      module On (x : πAb k (fiber∙ g) .fst) (z : πAb k (G.X 3) .fst)
        (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k f .fst z) (ghost : Kills f (2 + k))
        (y : S₊∙ q →∙ PointedArrow.Cofiber g) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
        private
          module E = Test.At.Along f g (5 + b) (3 + (c + r)) y d grade (C.grade r)
          module Y = Boundary.At.Along f g k x z lifted ghost y rep
          module J = Z.On r ok E.form
        abstract
          agrees : (h : B.B 1 .fst) → E.form .fst .fst (U.row r ok .fst h)
            ≡ S.read (coHomFun∙ q y (R.With.unit right 1 r ok .fst h))
          agrees h = J.agrees (E.incoming Y.cycle) h ∙ E.reads (R.With.unit right 1 r ok .fst h)
