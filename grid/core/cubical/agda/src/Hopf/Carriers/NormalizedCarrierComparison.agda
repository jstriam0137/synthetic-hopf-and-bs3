{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.NormalizedCarrierComparison where

-- Combine environment factorization with a whole normalized reader
-- comparison. The ambient input is arbitrary, not assumed solid.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedAssociativity using (composeAssociative)

private
  variable ℓX ℓV ℓK ℓT ℓS : Level

abstract
  throughEnvironments :
    {X : Type ℓX} {V : Type ℓV} {K : Type ℓK} {T : Type ℓT} {S : Type ℓS}
    (ambient : X → V) (large : X → K) (small : X → T) (constant : X → S)
    (largeEnvironment : NormalizedMap ambient large)
    (smallEnvironment : NormalizedMap ambient small)
    (refinement : NormalizedMap large small)
    (smallReader : NormalizedMap small constant)
    (largeReader : NormalizedMap large constant)
    (environmentPath : composeNormalized ambient large small largeEnvironment refinement
      ≡ smallEnvironment)
    (readerPath : composeNormalized large small constant refinement smallReader
      ≡ largeReader) →
    composeNormalized ambient small constant smallEnvironment smallReader
      ≡ composeNormalized ambient large constant largeEnvironment largeReader
  throughEnvironments ambient large small constant largeEnvironment smallEnvironment
    refinement smallReader largeReader environmentPath readerPath =
    cong (λ e → composeNormalized ambient small constant e smallReader)
      (sym environmentPath)
    ∙ composeAssociative ambient large small constant
        largeEnvironment refinement smallReader
    ∙ cong (composeNormalized ambient large constant largeEnvironment) readerPath
