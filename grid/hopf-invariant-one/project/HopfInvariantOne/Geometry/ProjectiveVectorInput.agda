{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveVectorInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Vec.Base using (replicate; []; _∷_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as V
import HopfInvariantOne.Geometry.ProjectivePowerCoordinates as P
import HopfInvariantOne.Geometry.ProjectiveLabeledVector as L
import HopfInvariantOne.Geometry.ProjectiveDyadicExpansion as D
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as T

private
  axis-degree : ∀ r → V.product r (V.exponents r (replicate 0)) .fst ≡ suc r
  axis-degree zero = refl
  axis-degree (suc r) = cong (_+ 1) (axis-degree r) ∙ +-suc (suc r) 0 ∙ cong suc (+-zero (suc r))

module At (r : ℕ) where
  X = P.Product r
  term = D.decode (L.monomial (V.axes r) (replicate 0))
  module O = V.On.A X using (read; realize; module Q)
  module R = T.Tag.Read X Scalars using (read)
  degree : M.degree term ≡ suc r
  degree = cong fst (V.represents r (replicate 0)) ∙ axis-degree r
  class : coHom (suc r) ℤ/2 X
  class = subst (λ d → coHom d ℤ/2 X) degree (O.realize term)
  realizes : Path (V.On.T.Class X) (M.degree term , O.realize term) (suc r , class)
  realizes = ΣPathP (degree , subst-filler (λ d → coHom d ℤ/2 X) degree (O.realize term))
  reads : (ρ : O.Q.Coordinates) → ρ (suc r) .fst class ≡ O.read ρ term
  reads ρ = cong (R.read ρ) (sym realizes)
