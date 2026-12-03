{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Evaluation.CanonicalComparison where

open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedAssociativity using (strictPrecomposeAsComposition)

abstract
  comparison : ∀ {ℓx ℓs ℓt ℓb} {X : Type ℓx} {S : Type ℓs} {T : Type ℓt} {B : Type ℓb}
    (unit : X → S) (environment : S → T) (constant : X → B)
    (model native : NormalizedMap (λ x → environment (unit x)) constant)
    (restriction : NormalizedMap unit constant)
    (modelPath : model ≡ native)
    (readback : strictPrecomposeNormalized unit environment constant native ≡ restriction) →
    composeNormalized unit (λ x → environment (unit x)) constant (environment , λ x → refl) model ≡ restriction
  comparison unit environment constant model native restriction modelPath readback =
    sym (strictPrecomposeAsComposition unit environment constant model)
      ∙ cong (strictPrecomposeNormalized unit environment constant) modelPath ∙ readback
