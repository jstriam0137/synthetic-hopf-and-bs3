{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-square)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
import HopfInvariantOne.Geometry.RelativeLoopSquareNaturality as Square
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E

module At {A B A' B' : Pointed₀} (f : A →∙ B) (g : A' →∙ B') (a : A →∙ A') (b : B →∙ B') (e : b ∘∙ f ≡ g ∘∙ a) where
  module S = Square.At f g a b e using (module C; module T; module P; module R; square)
  module Q = PointedArrow g using (Cofiber)
  module In (n : ℕ) where
    private module V = E.Evaluation ℤ/2 (suc n) using (evaluate; evaluate-natural)
    comparison : (x : πAb n (fiber∙ f) .fst) → πAbMap (suc n) S.C.map .fst (D.relative-to-cofiber n f .fst x)
      ≡ D.relative-to-cofiber n g .fst (πAbMap n S.T.on-fiber .fst x)
    comparison x = sym (loop-shift-natural-point n S.C.map (πAbMap n S.P.relative-loop .fst x))
      ∙ cong (homotopy-loop-shift-one n Q.Cofiber .fst .fst) (πAbMap-square n S.P.relative-loop S.R.relative-loop S.T.on-fiber (Ω→ S.C.map) S.square x)
    pairing : (x : πAb n (fiber∙ f) .fst) (u : coHomRed (3 + n) ℤ/2 Q.Cofiber) →
      D.relative-evaluation n f (coHomFun∙ (3 + n) S.C.map u) .fst x ≡ D.relative-evaluation n g u .fst (πAbMap n S.T.on-fiber .fst x)
    pairing x u = cong (λ h → h .fst (D.relative-to-cofiber n f .fst x)) (V.evaluate-natural S.C.map u) ∙ cong (V.evaluate u .fst) (comparison x)
