{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.EquivalenceTransport where

-- Keep equivalence-proof transport and cancellation opaque before the
-- large bounded cochain types are substituted into the elementary laws.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties

private
  variable
    ℓP ℓA ℓB : Level

abstract
  alongMap : {A : Type ℓA} {B : Type ℓB} {f g : A → B} →
    ((a : A) → f a ≡ g a) → isEquiv f → isEquiv g
  alongMap h = subst isEquiv (funExt h)

  cancelReference : {P : Type ℓP} {A : Type ℓA} {B : Type ℓB}
    (rho : P → A) (f : A → B) (sigma : P → B)
    (square : (p : P) → f (rho p) ≡ sigma p) →
    isEquiv rho → isEquiv sigma → isEquiv f
  cancelReference rho f sigma square old new =
    isEquiv[f∘equivFunA≃B]→isEquiv[f] f (rho , old)
      (alongMap (λ p → sym (square p)) new)
