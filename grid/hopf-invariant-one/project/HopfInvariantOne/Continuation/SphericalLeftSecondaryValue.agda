{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalLeftSecondaryValue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Lifts
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Continuation.SecondarySphericalTest as Test
import HopfInvariantOne.Continuation.SphericalBoundaryEvaluation as Boundary

module At (tower : TowerSix ℓ-zero) (n : ℕ) (hom : isHomogeneous (fiber∙ (TowerSix.i₂ tower))) where
  private
    module T = TowerSix tower
    module L = Lifts.At T.i₂ T.i₁ hom (suc n)
    a = 2 + n
    module V = E.Evaluation ℤ/2 a
    f = T.i₃
    ε = PointedArrow.quotient f
  module On (x : πAb a (fiber∙ L.strict) .fst) where
    open Test.At.Strict.On tower n hom x public using (absolute; cycle; represents)
    abstract
      reads : (u : coHomRed (4 + n) ℤ/2 (PointedArrow.Cofiber f)) →
        V.evaluate u .fst (πAbMap a ε .fst absolute) ≡ D.relative-evaluation (suc n) f u .fst (cycle .fst)
      reads u = cong (V.evaluate u .fst) (sym (Boundary.At.quotient f (suc n) absolute))
