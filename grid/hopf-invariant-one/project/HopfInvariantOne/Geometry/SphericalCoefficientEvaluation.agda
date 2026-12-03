{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalCoefficientEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereFundamentalCross as Lines
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Product
import HopfInvariantOne.Geometry.InitialCoordinateParity as Initial
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)

module At (k : ℕ) where
  n = 2 + k
  module T = Lines.Top n
  module V = Ev.Evaluation ℤ/2 k
  module C = Reps.At {ℓ-zero} k
  private
    id-class = C.cl (idfun∙ T.S)
    coefficient = Ev.Coefficients.coefficient-hom ℤ/2 k

  abstract
    on-sphere : (u : coHomRed n ℤ/2 T.S) → V.evaluate u .fst id-class ≡ T.read u
    on-sphere = Product.cases n (λ u → V.evaluate u .fst id-class ≡ T.read u)
      (Linear.Pairing.evaluation-zero k id-class ∙ sym T.read-zero)
      (cong (coefficient .fst) (C.natural T.gen (idfun∙ T.S))
        ∙ Initial.Sphere.identity-observation k ∙ sym T.read-one)

    evaluate : {A : Pointed₀} (f : T.S →∙ A) (u : coHomRed n ℤ/2 A)
      → V.evaluate u .fst (C.cl f) ≡ T.read (coHomFun∙ n f u)
    evaluate f u = cong (V.evaluate u .fst) (sym (C.natural f (idfun∙ T.S) ∙ cong C.cl (∘∙-idˡ f)))
      ∙ sym (cong (λ h → h .fst id-class) (V.evaluate-natural f u))
      ∙ on-sphere (coHomFun∙ n f u)
