{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.InductiveIdentityComposition where

open import Cubical.Foundations.Prelude
open import Hopf.Foundations.InductiveIdentity using (Identity; identity; cast)

compose : ∀ {ℓ} {A : Type ℓ} {a b c : A} →
  Identity a b → Identity b c → Identity a c
compose identity identity = identity

pairIdentity : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} {a a' : A}
  (p : Identity a a') (b : B a) (b' : B a') →
  Identity (cast B p b) b' → Identity {A = Σ A B} (a , b) (a' , b')
pairIdentity identity b .b identity = identity
