{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeTensorShortRestriction where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Lifts
import HopfInvariantOne.Serre.MixedFiberCores as Core
import HopfInvariantOne.Continuation.StrictRightShortening as Short
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart
import HopfInvariantOne.Continuation.NativeVerticalTensorEvaluation as Tensor
import HopfInvariantOne.Continuation.NativeVerticalTensorAmbient as Quot
import HopfInvariantOne.Continuation.SphericalSmashPairNaturality as Natural
import HopfInvariantOne.Continuation.SphericalPairAmbientRead as Ambient

module At {X U A B C : Pointed₀} (a : X →∙ U) (f : A →∙ B) (g : B →∙ C) where
  private
    module S = Short.At f g
    gg = g ∘∙ f
    module H = Chart.At X A (gg .fst)
    module V = Core.Vertical X A (gg .fst)
    Q = PointedArrow.Cofiber g
    qs = a ⋀→∙ PointedArrow.quotient g
    lower = idfun∙ X ⋀→∙ S.rebase
    upper = a ⋀→∙ S.map
    axis = idfun∙ X ⋀→∙ H.G.quotient
    square : upper ∘∙ axis ≡ qs ∘∙ lower
    square = sym (⋀→∙-comp (idfun∙ X) a H.G.quotient S.map) ∙ cong ((a ∘∙ idfun∙ X) ⋀→∙_) S.quotient
      ∙ ⋀→∙-comp (idfun∙ X) a S.rebase (PointedArrow.quotient g)
  module In (p q : ℕ) where
    private
      d = 3 + ((2 + p) + q)
      s = p + (3 + q)
      d′ = 2 + s
      module R = Quot.Regrade p q
      module T = Tensor.At X A (gg .fst) p q
      module E′ = E.Evaluation ℤ/2 s
      module P = Mixed.At p (suc q) U Q
      module F = Exact.Functor ℤ/2 d′
    module Test (u : coHomRed d ℤ/2 H.C.Cofiber) (w : coHomRed d ℤ/2 (U ⋀∙ Q))
      (agree : coHomFun∙ d H.C.quotient u ≡ coHomFun∙ d lower (coHomFun∙ d qs w)) where
      cartesian = R.cast (U ⋀∙ Q) w
      private
        native = T.tensor u
        pulled = coHomFun∙ d′ upper cartesian
        common : coHomFun∙ d′ axis native ≡ coHomFun∙ d′ axis pulled
        common = Quot.At.In.reads X A (gg .fst) p q u ∙ cong (R.cast (X ⋀∙ S.C′)) agree
          ∙ R.natural lower (coHomFun∙ d qs w) ∙ cong (coHomFun∙ d′ lower) (R.natural qs w)
          ∙ F.compose lower qs cartesian ∙ cong (λ j → coHomFun∙ d′ j cartesian) (sym square)
          ∙ sym (F.compose axis upper cartesian)
      module On {A′ : Pointed₀} (h : A′ →∙ A) (hf : isHomogeneous (fiber∙ f)) (hg : isHomogeneous (fiber∙ g))
        (x : πAb p X .fst) (y : πAb q (fiber∙ S.strict) .fst) (v : πAb q A′ .fst)
        (lifted : πAbMap q (Fiber.projection S.strict) .fst y ≡ πAbMap q h .fst v) (ghost : Kills h (2 + q)) where
        private
          module M = Ambient.At h S.strict X p q x y v lifted ghost
          module L = Lifts.At f g hf q
          r = D.relative-to-cofiber q S.strict .fst y
        abstract
          evaluates : D.relative-evaluation ((2 + p) + q) V.v u .fst (Pair.Smash.pairing p q V.core x y) ≡
            E′.evaluate cartesian .fst (P.loop-product (πAbMap p a .fst x)
              (D.relative-to-cofiber q g .fst (πAbMap q L.read .fst y)))
          evaluates = T.On.evaluates x y u ∙ M.agrees native pulled common
            ∙ Natural.At.In.reads a S.map p (suc q) cartesian x r
            ∙ cong (λ z → E′.evaluate cartesian .fst (P.loop-product (πAbMap p a .fst x) z)) (S.Along.reads hf hg q y)
