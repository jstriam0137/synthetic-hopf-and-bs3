{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentityPathMap where
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.InductiveIdentity using (Identity; castPath)

-- This module exports an inferred path-map interface; endpoints are declared
-- once and supplied explicitly.  Both certificates remain ordinary relevant
-- inductive identities, and castPath computes only on their constructors.
module PathMap {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'}
  (f : A → B) (a b : A) (a' b' : B)
  (atStart : Identity (f a) a') (atEnd : Identity (f b) b') where
  mapPath : a ≡ b → a' ≡ b'
  mapPath p = castPath {A = B} {a = f a} {a' = a'} {b = f b} {b' = b'}
    atStart atEnd (cong f p)

module PathCast {ℓ : Level} {A : Type ℓ} (a b a' b' : A)
  (atStart : Identity a a') (atEnd : Identity b b') where
  cast : a ≡ b → a' ≡ b'
  cast p = castPath {A = A} {a = a} {a' = a'} {b = b} {b' = b'} atStart atEnd p
