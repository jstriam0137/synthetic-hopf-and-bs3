{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedIdentityPackagePrecomposition where

-- Precompose the ENTIRE normalized boundary/operator package. A cached
-- ordinary fibrant Identity certifies its input on constants. When the
-- certificate is a constructor, both value and normalization are the
-- original strict precomposition. No field is discarded or irrelevant.
open import Cubical.Foundations.Prelude
open import Hopf.Carriers.Base.CarrierNaturality using (Package; strictPrecomposePackage)
import Hopf.Foundations.InductiveIdentity as Id

module Construction {ℓX ℓS ℓE ℓB : Level}
  {X : Type ℓX} {S : Type ℓS} {E : Type ℓE} {B : Type ℓB}
  (unit : X → S) (middle : X → E) (constant : X → B)
  (pre : S → E) (unitIdentity : Id.Identity (λ x → pre (unit x)) middle)
  (package : Package middle constant) where

  adjusted : Package (λ x → pre (unit x)) constant
  adjusted = Id.cast {A = X → E}
    (λ c → Package c constant) (Id.reverse unitIdentity) package

  result : Package unit constant
  result = strictPrecomposePackage unit pre constant adjusted
