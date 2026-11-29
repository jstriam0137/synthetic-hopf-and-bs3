{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentityPathOrientation where

-- The two endpoint-oriented Path projections of one ordinary Identity
-- agree. This compares two presentations of the SAME proof; it does not
-- assert uniqueness of arbitrary paths or equality reflection.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right

orientation : ∀ {ℓ} {A : Type ℓ} {a b : A} (p : Id.Identity a b) →
  Id.Identity (Id.identityToPath p) (Right.rightPath p)
orientation Id.identity = Id.identity

module Normalized {ℓX ℓS ℓB : Level}
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) (f : S → B)
  (normal : (x : X) → Id.Identity (constant x) (f (unit x))) where

  leftNormalized rightNormalized : NormalizedMap unit constant
  leftNormalized = f , (λ x → Id.identityToPath (normal x))
  rightNormalized = f , (λ x → Right.rightPath (normal x))

  comparison : leftNormalized ≡ rightNormalized
  comparison i = f , (λ x → Id.identityToPath (orientation (normal x)) i)

  sameFunction : cong fst comparison ≡ refl
  sameFunction = refl
