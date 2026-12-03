{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeCartesianLeftRead where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Lifts
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Formula
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart
import HopfInvariantOne.Continuation.NativeCornerAmbientBridge as Bridge
import HopfInvariantOne.Continuation.CartesianOneLetterThree as Three
import HopfInvariantOne.Continuation.NativeTensorShortRestriction as Short
import HopfInvariantOne.Continuation.NativeVerticalTensorAmbient as Regrade
import HopfInvariantOne.Continuation.NativeShiftedCornerVertex as Vertex
import HopfInvariantOne.Continuation.SphericalPointedSlantEvaluation as Read
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.ProductCornerWindow as Window
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Continuation.NativeLeftCocycleTest as Cocycle

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) where
  private
    module C = Window.At (Smash.smashGrid X Y f g)
    module K = Corner.At X (λ j → Y (suc j)) f (λ j → g (suc j)) 1 0
    module S = Slot.At X Y f g
    module V = Vertex.At X Y f g
    ff = f 1 ∘∙ f 2
    gg = g 1 ∘∙ g 2
    module H = Chart.At (X 3) (Y 3) (gg .fst)
    a = PointedArrow.quotient (f 3)
    b = PointedArrow.quotient (g 1)
    lower = idfun∙ (X 3) ⋀→∙ V.rebase
    ε = PointedArrow.quotient (C.d 4)
  module Into (tower : TowerSix ℓ-zero) where
    private module U = TowerSix tower
    module Along (φ : C.C 4 →∙ U.X₃) (ψ : C.C 5 →∙ U.X₄) (sq : φ ∘∙ C.d 4 ≡ U.i₃ ∘∙ ψ)
      (top : K.N.Kar →∙ U.X₅) (corner : (((φ ∘∙ C.corner 2) ∘∙ K.middle) ∘∙ K.N.k) ≡ (U.i₃ ∘∙ U.i₄) ∘∙ top)
      (conn : isConnected 3 (typ (fiber∙ (U.i₃ ∘∙ U.i₄)))) (hom : isHomogeneous (fiber∙ U.i₃)) where
      private
        module B = Bridge.At.Into X Y f g U.i₃ U.i₄ φ ψ sq top corner hom
        module N = Formula.At.Corner (X 3) (Y 3) (ff .fst) (gg .fst) tower
          ((φ ∘∙ C.corner 2) ∘∙ K.middle) top corner conn hom
      module Degree (p q : ℕ) (u : coHomRed (3 + ((2 + p) + q)) ℤ/2 (PointedArrow.Cofiber U.i₃)) where
        private
          d = 3 + ((2 + p) + q)
          s = p + (3 + q)
          qs = a ⋀→∙ b
          module F = Exact.Functor ℤ/2 d
          module M = B.On p q u
          module R = Regrade.Regrade p q
          module Sh = Short.At.In a (g 2) (g 1) p q
          module P = Mixed.At p (suc q) (S.CF 3) (S.CG 1)
          module V′ (i : ℕ) = E.Evaluation ℤ/2 i using (evaluate)
          w = coHomFun∙ d (S.one 3) M.layer
        layer = R.cast (S.layer 4 0 0) M.layer
        private
          slot = Three.At.reads X Y f g ℤ/2 (2 + ((2 + p) + q)) M.layer
          agree : coHomFun∙ d H.C.quotient M.test ≡ coHomFun∙ d lower (coHomFun∙ d qs w)
          agree = M.agrees ∙ sym (F.compose lower V.vertex (coHomFun∙ d ε M.layer))
            ∙ cong (coHomFun∙ d lower) (F.compose V.vertex ε M.layer ∙ sym slot)
          module T = Sh.Test M.test w agree
        module On (hf : isHomogeneous (fiber∙ (g 2))) (hg : isHomogeneous (fiber∙ (g 1)))
          (x : πAb p K.N.J.FiberF .fst) (y : πAb q K.N.J.FiberG .fst)
          (v : πAb q (Y 4) .fst)
          (lifted : πAbMap q (Fiber.projection H.arrow) .fst y ≡ πAbMap q (g 3) .fst v) (ghost : Kills (g 3) (2 + q)) where
          private
            module NR = N.On p q x y
            module NM = N.Mixed.On p q x y
            module L = Lifts.At (g 2) (g 1) hf q
            x₀ = NM.x₀
            right = D.relative-to-cofiber q (g 1) .fst (πAbMap q L.read .fst y)
            eval = D.relative-evaluation ((2 + p) + q) U.i₃ u .fst
            qx = πAbMap p a .fst x₀
            module Z = Shift.Window.Differential tower (suc (p + q)) using (module TH)
            module Test = Cocycle.Window.Test tower (suc (p + q)) u using (SphericallyClosed; class-zero)
          Zero = Z.TH.class NR.left ≡ Z.TH.Hg.0g
          Closed = Test.SphericallyClosed
          absolute = x₀
          quotient-absolute = qx
          module ReadAlong (β : Reps.At.A {ℓ-zero} (suc q) →∙ S.CG 1) (rep : Reps.At.cl (suc q) β ≡ right) where
            private module Read′ = Read.Spherical (S.CF 3) (S.CG 1) p (suc q) β
            abstract
              computes : eval (NR.left .fst) ≡ V′.evaluate p (S.slant 3 (2 + p) (3 + q) β .fst layer) .fst qx
              computes = cong eval NR.left-mixed ∙ sym (B.P.Test.reads p q u x₀ y)
                ∙ T.On.evaluates (g 3) hf hg x₀ y v lifted ghost
                ∙ cong₂ (λ z r → V′.evaluate s z .fst (P.loop-product qx r))
                    (R.natural (S.one 3) M.layer) (sym rep)
                ∙ Read′.reads (coHomFun∙ (2 + s) (S.one 3) layer) qx
              vanishes : (z : coHomRed (2 + p) ℤ/2 (S.CF 3)) →
                S.slant 3 (2 + p) (3 + q) β .fst layer ≡ z → Closed → Zero →
                V′.evaluate p z .fst qx ≡ fzero
              vanishes z align closed zero =
                cong (λ j → V′.evaluate p j .fst qx) (sym align)
                ∙ sym computes ∙ Test.class-zero closed NR.left zero
