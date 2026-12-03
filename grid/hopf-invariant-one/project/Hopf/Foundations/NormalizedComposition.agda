{-# OPTIONS --safe --cubical #-}

-- Compose complete normalized maps before instantiating large readers.
-- The ambient comparison is checked once on neutral function spaces.
module Hopf.Foundations.NormalizedComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)

private
  variable
    ℓX ℓR ℓS ℓT ℓB : Level

composeNormalized : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (middle : X → T) (constant : X → B)
  → NormalizedMap unit middle → NormalizedMap middle constant
  → NormalizedMap unit constant
composeNormalized unit middle constant first second =
  (fst second ∘ fst first) , λ x → snd second x ∙ cong (fst second) (snd first x)

abstract
  precomposeComposition : {X : Type ℓX} {R : Type ℓR}
    {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
    (unit : X → R) (restriction : R → S)
    (middle : X → T) (constant : X → B)
    (first : NormalizedMap (restriction ∘ unit) middle)
    (second : NormalizedMap middle constant) →
    strictPrecomposeNormalized unit restriction constant
      (composeNormalized (restriction ∘ unit) middle constant first second)
    ≡ composeNormalized unit middle constant
      (strictPrecomposeNormalized unit restriction middle first) second
  precomposeComposition unit restriction middle constant first second = refl

  naturalThroughEnvironment : {X : Type ℓX} {R : Type ℓR}
    {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
    (unit : X → R) (restriction : R → S)
    (middle : X → T) (constant : X → B)
    (oldEnvironment : NormalizedMap (restriction ∘ unit) middle)
    (newEnvironment : NormalizedMap unit middle)
    (environmentPath : strictPrecomposeNormalized unit restriction middle oldEnvironment
      ≡ newEnvironment)
    (reader : NormalizedMap middle constant) →
    strictPrecomposeNormalized unit restriction constant
      (composeNormalized (restriction ∘ unit) middle constant oldEnvironment reader)
    ≡ composeNormalized unit middle constant newEnvironment reader
  naturalThroughEnvironment unit restriction middle constant oldEnvironment
    newEnvironment environmentPath reader =
    cong (λ e → composeNormalized unit middle constant e reader) environmentPath
