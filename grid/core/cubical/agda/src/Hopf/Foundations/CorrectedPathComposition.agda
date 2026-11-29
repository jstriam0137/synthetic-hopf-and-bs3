{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.CorrectedPathComposition where

-- Composition of two naturality squares with explicit target paths.
-- No uniqueness principle is used by this pasting lemma.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; symDistr)

private
  variable ℓA ℓB ℓC : Level

abstract
  paste : {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
    (f : A → B) (g : B → C)
    {a₀ a₁ : A} {b₁ : B} {c₁ : C}
    (a : a₀ ≡ a₁) (b : f a₀ ≡ b₁) (c : g (f a₀) ≡ c₁)
    (targetF : f a₁ ≡ b₁) (targetG : g b₁ ≡ c₁)
    (targetGF : g (f a₁) ≡ c₁)
    (squareF : cong f a ≡ b ∙ sym targetF)
    (squareG : cong g b ≡ c ∙ sym targetG)
    (targetsCompose : cong g targetF ∙ targetG ≡ targetGF) →
    cong (λ x → g (f x)) a ≡ c ∙ sym targetGF
  paste f g a b c targetF targetG targetGF squareF squareG targetsCompose =
    cong (cong g) squareF
    ∙ cong-∙ g b (sym targetF)
    ∙ cong (_∙ sym (cong g targetF)) squareG
    ∙ sym (assoc c (sym targetG) (sym (cong g targetF)))
    ∙ cong (c ∙_) (sym (symDistr (cong g targetF) targetG))
    ∙ cong (λ p → c ∙ sym p) targetsCompose

  project : {A : Type ℓA} {B : Type ℓB} (f : A → B)
    {a b c : A} (before : a ≡ b) (after : a ≡ c) (target : b ≡ c)
    (square : before ≡ after ∙ sym target) →
    cong f before ≡ cong f after ∙ sym (cong f target)
  project f before after target square =
    cong (cong f) square ∙ cong-∙ f after (sym target)
