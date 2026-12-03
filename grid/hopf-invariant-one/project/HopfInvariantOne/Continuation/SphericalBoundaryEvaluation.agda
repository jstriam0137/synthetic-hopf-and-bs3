{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalBoundaryEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose-path)
open import HopfInvariantOne.Geometry.LoopShiftNaturality using (loop-shift-natural-point)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as Cogap
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Square
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D

module At {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    module C = PointedArrow f using (Cofiber; quotient)
    module F = Cogap.Cogap f using (relative-loop)
    module S = LES.Sequence f n using (boundary)
    module V = E.Evaluation ℤ/2 (suc n) using (evaluate; evaluate-natural)
    shift = homotopy-loop-shift-one n B .fst
    map = πAbMap (suc n) C.quotient .fst
  abstract
    quotient : (x : πAb (suc n) B .fst) →
      D.relative-to-cofiber n f .fst (S.boundary .fst x) ≡ map x
    quotient x = cong (homotopy-loop-shift-one n C.Cofiber .fst .fst)
      (map-compose-path n F.relative-loop (Fiber.boundary f) (Ω→ C.quotient)
        (Square.Quotient.relative-boundary-square f) (invEq shift x))
      ∙ loop-shift-natural-point n C.quotient (invEq shift x)
      ∙ cong map (secEq shift x)
    evaluates : (u : coHomRed (3 + n) ℤ/2 C.Cofiber) (x : πAb (suc n) B .fst) →
      D.relative-evaluation n f u .fst (S.boundary .fst x)
        ≡ V.evaluate (coHomFun∙ (3 + n) C.quotient u) .fst x
    evaluates u x = cong (V.evaluate u .fst) (quotient x)
      ∙ sym (cong (λ h → h .fst x) (V.evaluate-natural C.quotient u))
