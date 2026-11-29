{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport where

-- Base point changes are actual dependent transports of double loops.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws

private
  variable
    ℓ : Level
    X : Type ℓ

Double : {X : Type ℓ} → X → Type ℓ
Double x = refl {x = x} ≡ refl

carry : {x y : X} → x ≡ y → Double x → Double y
carry p = subst Double p

carry-refl : {x : X} (k : Double x) → carry refl k ≡ k
carry-refl = substRefl {B = Double}

carry-equiv : {x y : X} (p : x ≡ y) → Double x ≃ Double y
carry-equiv p = substEquiv Double p

carry-product : {x y : X} (p : x ≡ y) (a b : Double x)
  → carry p (a ∙ b) ≡ carry p a ∙ carry p b
carry-product {X = X} {x = x} p = J
  (λ y p → (a b : Double x) → carry p (a ∙ b) ≡ carry p a ∙ carry p b)
  (λ a b → carry-refl (a ∙ b) ∙ cong₂ _∙_ (sym (carry-refl a)) (sym (carry-refl b))) p

carry-unit : {x y : X} (p : x ≡ y) → carry p refl ≡ refl
carry-unit {x = x} p = J (λ y p → carry p refl ≡ refl) (carry-refl refl) p

carry-inverse : {x y : X} (p : x ≡ y) (a : Double x)
  → carry p (sym a) ≡ sym (carry p a)
carry-inverse {x = x} p = J
  (λ y p → (a : Double x) → carry p (sym a) ≡ sym (carry p a))
  (λ a → carry-refl (sym a) ∙ cong sym (sym (carry-refl a))) p
