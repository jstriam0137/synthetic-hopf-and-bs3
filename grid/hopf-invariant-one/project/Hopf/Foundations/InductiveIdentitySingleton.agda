{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentitySingleton where

open import Cubical.Foundations.Prelude
import Hopf.Foundations.InductiveIdentity as Id

-- Change both endpoints before making a singleton. The whole path is
-- retained; this lemma does not use proof irrelevance for paths.
mapEndpoint : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
  {a b : A} {a' b' : B}
  (source : Id.Identity (f a) a') (normal : Id.Identity (f b) b')
  (path : a ≡ b) →
  Id.Identity {A = singl a'}
    (f b , Id.castPath source Id.identity (cong f path))
    (b' , Id.castPath source normal (cong f path))
mapEndpoint f Id.identity Id.identity path = Id.identity
