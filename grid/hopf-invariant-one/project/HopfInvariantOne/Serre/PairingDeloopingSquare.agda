{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.PairingDeloopingSquare where

-- Algebra of the actual pointed maps occurring in a delooping square.
-- This transfers a specified coefficient pairing square through the
-- actual input and output projections. No detection or lift is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀-fun≡)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Serre.LoopPairingNaturality as L

private variable ℓ : Level

strict-smash-agrees : {A B : Pointed ℓ} {U V : Type ℓ} (f : typ A → U) (g : typ B → V)
  → _⋀→∙_ {A = A} {B = B} (f , refl) (g , refl)
    ≡ _⋀∙→refl_ {A = A} {B = B} f g
strict-smash-agrees {A = A} {B = B} f g = ΣPathP
  ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
    (λ a → flipSquare (sym (rUnit (push (inl (f a))))))
    (λ b → flipSquare (sym (rUnit (push (inr (g b)))))))) , refl)

product-square : {X₀ X₁ Y A₀ A₁ B : Pointed ℓ}
  (x₀ : X₀ →∙ A₀) (x₁ : X₁ →∙ A₁) (y : Y →∙ B)
  (d₀ : A₀ →∙ Ω A₁) (d₁ : X₀ →∙ Ω X₁)
  → Ω→ x₁ ∘∙ d₁ ≡ d₀ ∘∙ x₀
  → (d₀ ⋀→∙ idfun∙ B) ∘∙ (x₀ ⋀→∙ y)
    ≡ (Ω→ x₁ ⋀→∙ y) ∘∙ (d₁ ⋀→∙ idfun∙ Y)
product-square {Y = Y} {B = B} x₀ x₁ y d₀ d₁ s =
  sym (⋀→∙-comp x₀ d₀ y (idfun∙ B))
  ∙ cong₂ _⋀→∙_ (sym s) (∘∙-idʳ y ∙ sym (∘∙-idˡ y))
  ∙ ⋀→∙-comp d₁ (Ω→ x₁) (idfun∙ Y) y

module Construction {X₀ X₁ Y Z₀ Z₁ A₀ A₁ B C₀ C₁ : Pointed ℓ}
  (x₀ : X₀ →∙ A₀) (x₁ : X₁ →∙ A₁) (y : Y →∙ B)
  (z₀ : Z₀ →∙ C₀) (z₁ : Z₁ →∙ C₁)
  (μ₀ : A₀ ⋀∙ B →∙ C₀) (μ₁ : A₁ ⋀∙ B →∙ C₁)
  (ν₀ : X₀ ⋀∙ Y →∙ Z₀) (ν₁ : X₁ ⋀∙ Y →∙ Z₁)
  (dA : A₀ →∙ Ω A₁) (dC : C₀ →∙ Ω C₁)
  (dX : X₀ →∙ Ω X₁) (dZ : Z₀ →∙ Ω Z₁)
  (lower : z₀ ∘∙ ν₀ ≡ μ₀ ∘∙ (x₀ ⋀→∙ y))
  (upper : z₁ ∘∙ ν₁ ≡ μ₁ ∘∙ (x₁ ⋀→∙ y))
  (x-square : Ω→ x₁ ∘∙ dX ≡ dA ∘∙ x₀)
  (z-square : Ω→ z₁ ∘∙ dZ ≡ dC ∘∙ z₀)
  (coefficient : dC ∘∙ μ₀ ≡ L.loop-first μ₁ ∘∙ (dA ⋀→∙ idfun∙ B)) where

  source : X₀ ⋀∙ Y →∙ Ω Z₁
  source = dZ ∘∙ ν₀

  target : X₀ ⋀∙ Y →∙ Ω Z₁
  target = L.loop-first ν₁ ∘∙ (dX ⋀→∙ idfun∙ Y)

  projected-square : Ω→ z₁ ∘∙ source ≡ Ω→ z₁ ∘∙ target
  projected-square =
    sym (∘∙-assoc (Ω→ z₁) dZ ν₀)
    ∙ cong (_∘∙ ν₀) z-square
    ∙ ∘∙-assoc dC z₀ ν₀
    ∙ cong (dC ∘∙_) lower
    ∙ sym (∘∙-assoc dC μ₀ (x₀ ⋀→∙ y))
    ∙ cong (_∘∙ (x₀ ⋀→∙ y)) coefficient
    ∙ ∘∙-assoc (L.loop-first μ₁) (dA ⋀→∙ idfun∙ B) (x₀ ⋀→∙ y)
    ∙ cong (L.loop-first μ₁ ∘∙_) (product-square x₀ x₁ y dA dX x-square)
    ∙ sym (∘∙-assoc (L.loop-first μ₁) (Ω→ x₁ ⋀→∙ y) (dX ⋀→∙ idfun∙ Y))
    ∙ cong (_∘∙ (dX ⋀→∙ idfun∙ Y)) (sym (L.loop-first-natural x₁ y z₁ ν₁ μ₁ upper))
    ∙ ∘∙-assoc (Ω→ z₁) (L.loop-first ν₁) (dX ⋀→∙ idfun∙ Y)
