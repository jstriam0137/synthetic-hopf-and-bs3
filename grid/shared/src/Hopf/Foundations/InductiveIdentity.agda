{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentity where

-- An ordinary fibrant inductive identity, not a strict equality universe.
-- The checked equivalence with Path below rules out interpreting this as
-- a proof-irrelevant equality. No equality reflection or rewrite rule is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ
    B : Type ℓ'
    x y z : A

data Identity {ℓ : Level} {A : Type ℓ} (x : A) : A → Type ℓ where
  identity : Identity x x

identityToPath : Identity x y → x ≡ y
identityToPath identity = refl

pathToIdentity : x ≡ y → Identity x y
pathToIdentity {x = x} = J (λ y _ → Identity x y) identity

pathRoundTrip : (p : x ≡ y) → identityToPath (pathToIdentity p) ≡ p
pathRoundTrip {x = x} = J
  (λ y p → identityToPath (pathToIdentity p) ≡ p)
  (cong identityToPath (JRefl (λ y _ → Identity x y) identity))

identityRoundTrip : (p : Identity x y) → pathToIdentity (identityToPath p) ≡ p
identityRoundTrip {x = x} identity = JRefl (λ y _ → Identity x y) identity

identityPathIso : Iso (Identity x y) (x ≡ y)
identityPathIso .Iso.fun = identityToPath
identityPathIso .Iso.inv = pathToIdentity
identityPathIso .Iso.sec = pathRoundTrip
identityPathIso .Iso.ret = identityRoundTrip

cast : (F : A → Type ℓ') → Identity x y → F x → F y
cast F identity value = value

apply : (f : A → B) → Identity x y → Identity (f x) (f y)
apply f identity = identity

castPath : {a a' b b' : A} → Identity a a' → Identity b b' → a ≡ b → a' ≡ b'
castPath identity identity path = path

castIdentity : (F : A → Type ℓ') (value : F x) → cast F identity value ≡ value
castIdentity F value = refl

reverse : Identity x y → Identity y x
reverse identity = identity
