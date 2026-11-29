{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.PairGridSwapCarrierEvaluation9 where

-- The fixed source-coordinate change is induced from the complete native
-- theorem by equivalence induction, followed by an ordinary path of
-- incidence structures. The reference is the actual block-swap package.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Spheres.Index using (AlgebraCase)
import Hopf.Cochains.PairGridSwapPackages9 as Packages
import Hopf.Spheres.CarrierCoordinateEvaluation9 as Coordinates
import Hopf.Spheres.CarrierShapeEvaluation9 as Shapes
import Hopf.Foundations.NormalizedConstantComposition as Constants

module Construction (a : AlgebraCase) (X : Type₀) (cutoff : ℕ) where
  module B = Packages.Construction a
    using (module D; module C; module Pull; module Shape; module S;
      swap; swapIso; pulled; actual; shapePath; coordinates; shape;
      coordinatesIsChange; shapeIsChange; swapEquiv; swapConstant)
  module C = Coordinates.Construction B.D.AmbientInput B.D.AmbientProper
    B.D.AmbientFace B.D.ambient-weaken B.D.ambient-rank X cutoff
    using (BaseEvaluationData; transportEvaluationData; module Coordinate; module At)
  module A = C.At B.D.AmbientInput (isoToEquiv B.swapIso)
    using (changed)
  module S = Shapes.Construction B.D.AmbientInput B.D.AmbientInput
    B.D.AmbientProper B.D.AmbientFace B.D.ambient-weaken B.D.ambient-rank B.swap X cutoff
    using (postBy; postReference; transportEvaluationData; module At)

  BaseEvaluationData = C.BaseEvaluationData

  coordinateReference : S.At.Reference B.pulled
  coordinateReference = A.changed (C.Coordinate.change9 (isoToEquiv B.swapIso))

  actualReference : S.At.Reference B.actual
  actualReference U = equivFun (B.swapEquiv U X) , (λ x → sym (B.swapConstant U X x))

  abstract
    referenceEquation : S.postReference B.shapePath coordinateReference ≡ actualReference
    referenceEquation =
      sym (cong₂ (λ coordinates shape →
        S.postBy {before = B.pulled} {after = B.actual} shape (A.changed coordinates))
        B.coordinatesIsChange B.shapeIsChange)
      ∙ funExt (λ U → Constants.Construction.comparison
        (B.C.const9 U {X = X}) (B.Pull.Source.const9 (U ∘ B.swap) {X = X})
        (B.C.const9 (U ∘ B.swap) {X = X})
        (equivFun (B.Pull.coordinateEquiv B.coordinates U X))
        (equivFun (B.Shape.cochainEquiv B.shape (U ∘ B.swap) X))
        (B.Pull.constant B.coordinates U X)
        (B.Shape.constant B.shape (U ∘ B.swap) X))

  readback : BaseEvaluationData → S.At.Law B.actual actualReference
  readback base = subst (S.At.Law B.actual) referenceEquation
    (S.transportEvaluationData coordinateReference
      (C.transportEvaluationData base (isoToEquiv B.swapIso)) B.shapePath)
