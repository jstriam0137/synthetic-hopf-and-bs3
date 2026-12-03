{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalPointedSlantEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Continuation.SphericalSlantEvaluation as Eval
import HopfInvariantOne.Continuation.SphericalSlantPullback as Read

module Spherical (X Y : Pointed₀) (a b : ℕ) (v : S₊∙ (2 + b) →∙ Y) where
  private
    i = 2 + a
    j = 2 + b
    module Q = Eval.At.On X Y a b v using (coefficient; computes)
    module H = Read.At.Along X i j v using (slant)
    module M = Mixed.At a b X Y using (loop-product)
    module V (n : ℕ) = E.Evaluation ℤ/2 n using (evaluate)
    module S = Reps.At {ℓ-zero} b using (cl)
    same : (z : coHomRed (i + j) ℤ/2 (X ⋀∙ Y)) → Q.coefficient z ≡ H.slant z
    same = ST.elim {B = λ z → Q.coefficient z ≡ H.slant z} (λ _ → ST.isSetPathImplicit) λ _ → refl
  abstract
    reads : (z : coHomRed (i + j) ℤ/2 (X ⋀∙ Y)) (x : πAb a X .fst) →
      V.evaluate (a + j) z .fst (M.loop-product x (S.cl v)) ≡ V.evaluate a (H.slant z) .fst x
    reads z x = Q.computes z x ∙ cong (λ u → V.evaluate a {X = X} u .fst x) (same z)

