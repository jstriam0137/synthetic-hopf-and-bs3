{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.StaircaseProjectionComposition where

open import Cubical.Foundations.Prelude

on-quotient : ∀ {ℓ} {Q U T : Type ℓ} (φ ψ : Q → T) (enter quotient : U → Q) (normal : U → T)
  → ((z : Q) → φ z ≡ ψ z) → ((x : U) → enter x ≡ quotient x)
  → ((x : U) → ψ (quotient x) ≡ normal x)
  → (x : U) → φ (enter x) ≡ normal x
on-quotient φ ψ enter quotient normal selected agrees computes x =
  selected (enter x) ∙ cong ψ (agrees x) ∙ computes x

project : ∀ {ℓ} {L Q U T : Type ℓ}
  (actual : L → T) (underlying : L → Q) (φ : Q → T) (enter : U → Q) (collapse : L → U) (normal : U → T)
  → ((x : L) → actual x ≡ φ (underlying x)) → ((x : L) → underlying x ≡ enter (collapse x))
  → ((x : U) → φ (enter x) ≡ normal x)
  → (x : L) → actual x ≡ normal (collapse x)
project actual underlying φ enter collapse normal square restricts move x =
  square x ∙ cong φ (restricts x) ∙ move (collapse x)
