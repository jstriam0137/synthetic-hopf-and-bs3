{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedIdentityPrecomposition where

-- Cache a verified judgmental constant-input equation as an ordinary
-- fibrant Identity. Constructor certificates make these casts compute
-- to the original strict precomposition, including its normalization.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.InductiveIdentity as Id

module Construction {ℓX ℓS ℓE ℓB : Level}
  {X : Type ℓX} {S : Type ℓS} {E : Type ℓE} {B : Type ℓB}
  (unit : X → S) (middle : X → E) (constant : X → B)
  (pre : S → E) (unitIdentity : Id.Identity middle (λ x → pre (unit x)))
  (pair : NormalizedMap middle constant) where

  adjusted : NormalizedMap (λ x → pre (unit x)) constant
  adjusted = Id.cast (λ c → NormalizedMap c constant) unitIdentity pair

  result : NormalizedMap unit constant
  result = strictPrecomposeNormalized unit pre constant adjusted
