{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSlantOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Multiplication using (⋀S∙; isEquiv-⋀S)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Lines
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Coeff
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Continuation.SphericalSlantEvaluation as Slant

-- This is the sphere orientation used at the head of the geometric
-- convolution comparison, in every pair of positive stable degrees.
module At (p q : ℕ) where
  private
    P = 2 + p
    Q = 2 + q
    d = P + Q
    module A = Gen.Top P
    module B = Gen.Top Q
    module C = Gen.Top d
    module L = Lines.At P Q using (orientation; module Oriented)
    module F = Exact.Functor ℤ/2 d using (compose; identity)
    module S = Slant.At A.S B.S p q using (slant; evaluate)
    module M = Mixed.At p q A.S B.S using (loop-product; on-classes)
    module E (n : ℕ) = Eval.Evaluation ℤ/2 n using (evaluate)
    module R = RingStr (ℤ/2Ring .snd)
    α = Reps.At.cl p (idfun∙ A.S)
    β = Reps.At.cl q (idfun∙ B.S)
    forward = ⋀S∙ P Q
    backward = ≃∙map L.orientation
    product = Cross.At.cross A.S B.S P Q A.generator B.generator
    equiv : A.S ⋀∙ B.S ≃∙ C.S
    equiv = (forward .fst , isEquiv-⋀S P Q) , forward .snd
  orientation = coHomFun∙ d forward C.generator
  abstract
    cross : orientation ≡ product
    cross = cong (coHomFun∙ d forward) (sym (L.Oriented.on-fundamental L.orientation))
      ∙ F.compose forward backward product
      ∙ cong (λ m → coHomFun∙ d m product) (≃∙→ret/sec∙ equiv .fst) ∙ F.identity _ product
    value : E.evaluate (p + Q) orientation .fst (M.loop-product α β) ≡ fone
    value = cong (λ z → E.evaluate (p + Q) z .fst (M.loop-product α β)) cross
      ∙ M.on-classes A.generator B.generator α β
      ∙ cong₂ R._·_ (Coeff.At.on-sphere p A.generator ∙ A.read-one)
                    (Coeff.At.on-sphere q B.generator ∙ B.read-one) ∙ R.·IdR _
    fundamental : S.slant orientation β ≡ A.generator
    fundamental = isoFunInjective A.coordinate _ _
      (sym (Coeff.At.on-sphere p (S.slant orientation β)) ∙ sym (S.evaluate orientation α β)
        ∙ value ∙ sym A.read-one)
