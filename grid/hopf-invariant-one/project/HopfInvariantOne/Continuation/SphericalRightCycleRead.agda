{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalRightCycleRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Coeff
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps

module At {B C : Pointed₀} (g : B →∙ C) (k : ℕ) (x : πAb k (fiber∙ g) .fst) where
  private
    Q = PointedArrow.Cofiber g
    q = 3 + k
    H = coHomRed q ℤ/2 Q
    module S = Gen.Top q
    module N = Reps.At {ℓ-zero} (suc k)
    module V = Ev.Evaluation ℤ/2 (suc k)
    value : H → ℤ/2 .fst
    value u = D.relative-evaluation k g u .fst x
  module Along (y : S₊∙ q →∙ Q) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
    private
      pull = coHomFun∙ {G = ℤ/2} q y
    abstract
      scalar : (v : H) → S.read (pull v) ≡ value v
      scalar v = sym (Coeff.At.evaluate (suc k) y v) ∙ cong (V.evaluate v .fst) rep
      detects : (u v : H) → value u ≡ value v → pull u ≡ pull v
      detects u v e = isoFunInjective S.coordinate (pull u) (pull v) (scalar u ∙ e ∙ sym (scalar v))
