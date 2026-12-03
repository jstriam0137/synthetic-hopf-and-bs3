{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.MarkedPathPost where

-- Check path algebra before substituting the large cochain types.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)

abstract
  markedPathPost : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
    (f : A → B) {a b c d e : A}
    (north : a ≡ b) (meridian : a ≡ c)
    (south : c ≡ d) (matching : d ≡ e) →
    cong f ((sym north ∙ meridian) ∙ (south ∙ matching)) ≡
      (sym (cong f north) ∙ cong f meridian)
        ∙ (cong f south ∙ cong f matching)
  markedPathPost f north meridian south matching =
    cong-∙ f (sym north ∙ meridian) (south ∙ matching)
      ∙ cong₂ _∙_ (cong-∙ f (sym north) meridian)
        (cong-∙ f south matching)

  markedPathUnit : ∀ {ℓ} {A : Type ℓ} {a b : A} (p : a ≡ b)
    → (refl ∙ p) ∙ refl ≡ p
  markedPathUnit p = cong (_∙ refl) (sym (lUnit p)) ∙ sym (rUnit p)
