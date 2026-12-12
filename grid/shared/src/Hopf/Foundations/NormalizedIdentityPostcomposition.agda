{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedIdentityPostcomposition where

-- A transparent constructor certificate shares a previously checked
-- constant-input equation while retaining the original normalized map.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Foundations.InductiveIdentity as Id

module Construction {ℓX ℓS ℓB ℓE : Level}
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB} {E : Type ℓE}
  (unit : X → S) (before : X → B) (after : X → E)
  (post : B → E) (constantIdentity : Id.Identity (λ x → post (before x)) after)
  (pair : NormalizedMap unit before) where

  result : NormalizedMap unit after
  result = Id.cast (NormalizedMap unit) constantIdentity
    (postcomposeNormalized unit before post pair)
