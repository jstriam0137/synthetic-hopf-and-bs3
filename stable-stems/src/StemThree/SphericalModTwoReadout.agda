{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.SphericalModTwoReadout where

-- A nonzero spherical mod-two cohomology restriction produces an actual
-- coefficient homomorphism taking the sphere class to one. Keeping
-- this theorem generic prevents normalization of a chosen EM map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Read
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Evaluation

abstract
  readout : (k : ℕ) {X : Pointed₀} (f : S₊∙ (2 + k) →∙ X)
    (u : coHomRed (2 + k) ℤ/2 X)
    → ¬ (coHomFun∙ (2 + k) f u ≡ 0ₕ∙ (2 + k))
    → Σ[ e ∈ AbGroupHom (πAb k X) ℤ/2 ]
        e .fst (Reps.At.cl {ℓ-zero} k {X = X} f) ≡ fone
  readout k {X} f u nz = Evaluation.Evaluation.evaluate ℤ/2 k {X = X} u ,
    Read.At.evaluate k {A = X} f u
    ∙ cong (Sphere.Top.read (2 + k))
        (Sphere.Top.nonzero→generator (2 + k) (coHomFun∙ (2 + k) f u) nz)
    ∙ Sphere.Top.read-one (2 + k)
