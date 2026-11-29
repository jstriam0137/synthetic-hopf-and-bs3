{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedAmbientComparison where

-- Exporting this neutral construction through a module application avoids
-- re-elaborating an expanded cochain equality in each reader stage.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized; naturalThroughEnvironment)

module Construction {ℓX ℓR ℓS ℓT ℓB : Level}
  {X : Type ℓX} {R : Type ℓR} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (unit : X → R) (restriction : R → S)
  (middle : X → T) (constant : X → B)
  (oldEnvironment : NormalizedMap (λ x → restriction (unit x)) middle)
  (newEnvironment : NormalizedMap unit middle)
  (environmentPath : strictPrecomposeNormalized unit restriction middle oldEnvironment
    ≡ newEnvironment)
  (reader : NormalizedMap middle constant)
  where

  comparison : strictPrecomposeNormalized unit restriction constant
      (composeNormalized (λ x → restriction (unit x)) middle constant oldEnvironment reader)
    ≡ composeNormalized unit middle constant newEnvironment reader
  comparison = naturalThroughEnvironment unit restriction middle constant
    oldEnvironment newEnvironment environmentPath reader
