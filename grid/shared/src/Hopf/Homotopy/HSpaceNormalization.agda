{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.HSpaceNormalization where

-- Normalize an actual binary operation from its two equivalent unit
-- translations.  The displayed formula is retained; coherence modifies
-- the right unit path, not the binary operation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.HSpace using (HSpace)

private
  variable
    ℓ : Level
    A : Type ℓ

cancelRight : {x y z : A} {p q : x ≡ y} (r : y ≡ z) →
  p ∙ r ≡ q ∙ r → p ≡ q
cancelRight {p = p} {q = q} r e =
  sym (compPathr-cancel (sym r) p)
  ∙ cong (_∙ sym r) e
  ∙ compPathr-cancel (sym r) q

homotopyNatural : (f : A → A) (h : (x : A) → f x ≡ x)
  {x y : A} (p : x ≡ y) → cong f p ∙ h y ≡ h x ∙ p
homotopyNatural f h {x = x} = J
  (λ y p → cong f p ∙ h y ≡ h x ∙ p)
  (sym (lUnit (h x)) ∙ rUnit (h x))

homotopySelf : (f : A → A) (h : (x : A) → f x ≡ x) (x : A) →
  cong f (h x) ≡ h (f x)
homotopySelf f h x = cancelRight (h x) (homotopyNatural f h (h x))

module Coherence (A : Pointed ℓ) (μ : typ A → typ A → typ A)
  (leftUnit : (x : typ A) → μ (pt A) x ≡ x)
  (rightUnit : (x : typ A) → μ x (pt A) ≡ x) where

  right : (x : typ A) → μ x (pt A) ≡ x
  right x = sym (cong (μ x) (rightUnit (pt A)))
    ∙ (cong (μ x) (leftUnit (pt A)) ∙ rightUnit x)

  corner : leftUnit (pt A) ≡ right (pt A)
  corner = sym (compPathl-cancel (sym a) (leftUnit (pt A)))
    ∙ cong (sym a ∙_) equation
    where
    a = cong (μ (pt A)) (rightUnit (pt A))
    b = cong (μ (pt A)) (leftUnit (pt A))
    equation : a ∙ leftUnit (pt A) ≡ b ∙ rightUnit (pt A)
    equation = homotopyNatural (μ (pt A)) leftUnit (rightUnit (pt A))
      ∙ cong (_∙ rightUnit (pt A)) (sym (homotopySelf (μ (pt A)) leftUnit (pt A)))

  hspace : HSpace A
  HSpace.μ hspace = μ
  HSpace.μₗ hspace = leftUnit
  HSpace.μᵣ hspace = right
  HSpace.μₗᵣ hspace = corner

module FromTranslations (A : Pointed ℓ) (raw : typ A → typ A → typ A)
  (leftEquiv : isEquiv (raw (pt A)))
  (rightEquiv : isEquiv (λ x → raw x (pt A))) where

  L R : typ A ≃ typ A
  L = raw (pt A) , leftEquiv
  R = (λ x → raw x (pt A)) , rightEquiv

  multiply : typ A → typ A → typ A
  multiply x y = invEq L (raw (invEq R (equivFun L x)) y)

  leftUnit : (x : typ A) → multiply (pt A) x ≡ x
  leftUnit x = cong (λ a → invEq L (raw a x)) (retEq R (pt A))
    ∙ retEq L x

  rightUnit : (x : typ A) → multiply x (pt A) ≡ x
  rightUnit x = cong (invEq L) (secEq R (equivFun L x)) ∙ retEq L x

  module Coherent = Coherence A multiply leftUnit rightUnit
  open Coherent public using (hspace; corner)

  normalizedMultiplicationFormula : (x y : typ A) → HSpace.μ hspace x y ≡
    invEq L (raw (invEq R (equivFun L x)) y)
  normalizedMultiplicationFormula x y = refl
