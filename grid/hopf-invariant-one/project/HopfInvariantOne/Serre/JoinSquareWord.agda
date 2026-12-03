{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.JoinSquareWord where

-- Reduction of the normalized four-edge join word when both axes are
-- explicitly trivialized. This is path algebra in an arbitrary type,
-- with no truncation, commutativity or omitted conjugation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)

private variable ℓ : Level

word : {Z : Type ℓ} {l₀ r₀ l r b : Z}
  → (c : l₀ ≡ b) (e₀₀ : l₀ ≡ r₀) (e₁₀ : l ≡ r₀) (e : l ≡ r) (e₀₁ : l₀ ≡ r)
  → b ≡ b
word c e₀₀ e₁₀ e e₀₁ = sym (sym e₀₀ ∙ c)
  ∙∙ ((sym e₁₀ ∙∙ e ∙∙ sym e₀₁) ∙ e₀₀) ∙∙ (sym e₀₀ ∙ c)

private
  refl-word : {Z : Type ℓ} {b : Z} (e : b ≡ b)
    → word refl (refl ∙ refl) (refl ∙ refl) e (refl ∙ refl) ≡ e
  refl-word {b = b} e = (λ i → word refl (h i) (h i) e (h i))
    ∙ (λ i → sym (h i) ∙∙ ((e ∙ refl) ∙ refl) ∙∙ h i)
    ∙ sym (rUnit ((e ∙ refl) ∙ refl)) ∙ sym (rUnit (e ∙ refl)) ∙ sym (rUnit e)
    where
    h : (refl ∙ refl) ≡ (refl {x = b})
    h = sym (rUnit refl)

axis-normalization : {Z : Type ℓ} {l₀ r₀ l r b : Z}
  (c : l₀ ≡ b) (d : r₀ ≡ b) (a : l ≡ b) (v : r ≡ b) (e : l ≡ r)
  → word c (c ∙ sym d) (a ∙ sym d) e (c ∙ sym v) ≡ (sym a ∙∙ e ∙∙ v)
axis-normalization c d a v e =
  (λ i → word (λ j → c (i ∨ j))
    ((λ j → c (i ∨ j)) ∙ (λ j → d (i ∨ ~ j)))
    ((λ j → a (i ∨ j)) ∙ (λ j → d (i ∨ ~ j)))
    (doubleCompPath-filler (sym a) e v i)
    ((λ j → c (i ∨ j)) ∙ (λ j → v (i ∨ ~ j))))
  ∙ refl-word (sym a ∙∙ e ∙∙ v)
