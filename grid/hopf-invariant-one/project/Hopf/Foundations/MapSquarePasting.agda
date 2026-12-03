{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.MapSquarePasting where

-- Paste on neutral types before substituting large cochain packages.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

abstract
  pasteEndpoint : ∀ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
    (f : A → B) (r : A → C) (s : B → C)
    (square : (x : A) → r x ≡ s (f x))
    (x : A) (y : B) (p : f x ≡ y) → r x ≡ s y
  pasteEndpoint f r s square x y p = square x ∙ cong s p

  liftEquivalencePath : ∀ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB}
    (e : A ≃ B) (x y : A) → equivFun e x ≡ equivFun e y → x ≡ y
  liftEquivalencePath e x y p =
    sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y
