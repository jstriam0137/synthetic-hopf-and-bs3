{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.WedgeProjectionNaturality where

-- Projection squares for the specified pushout equivalence of wedges.
-- The calculation includes the gluing path and the pointed component.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; proj⋁ₗ; proj⋁ᵣ)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.WedgeCongruence as W

private variable ℓ : Level

left : (A B : Pointed ℓ) → (A ⋁∙ₗ B) →∙ A
left A B = proj⋁ₗ , refl

right : (A B : Pointed ℓ) → (A ⋁∙ₗ B) →∙ B
right A B = proj⋁ᵣ , refl

module Strict (A B : Pointed ℓ) {X Y : Type ℓ}
  (e : typ A ≃ X) (f : typ B ≃ Y) where

  A' : Pointed _
  A' = X , e .fst (pt A)
  B' : Pointed _
  B' = Y , f .fst (pt B)

  e∙ : A ≃∙ A'
  e∙ = e , refl
  f∙ : B ≃∙ B'
  f∙ = f , refl

  module E = W.Construction e∙ f∙

  private
    forget-glue : {T : Type ℓ} (π : typ (A' ⋁∙ₗ B') → T)
      → cong π (cong (E.equivalence .fst .fst) (push tt)) ≡ cong π (push tt)
    forget-glue π = cong (cong π) E.glue
      ∙ cong-∙∙ π refl (push tt) refl
      ∙ sym (rUnit (cong π (push tt)))

  left-square : left A' B' ∘∙ ≃∙map E.equivalence ≡ ≃∙map e∙ ∘∙ left A B
  left-square = ΣPathP ((funExt λ
    { (inl x) → refl ; (inr y) → refl
    ; (push tt i) → λ j → forget-glue (left A' B' .fst) j i }) , refl)

  right-square : right A' B' ∘∙ ≃∙map E.equivalence ≡ ≃∙map f∙ ∘∙ right A B
  right-square = ΣPathP ((funExt λ
    { (inl x) → refl ; (inr y) → refl
    ; (push tt i) → λ j → forget-glue (right A' B' .fst) j i }) , refl)

module General {ℓ : Level} {A B A' B' : Pointed ℓ} (e : A ≃∙ A') (f : B ≃∙ B') where

  private
    Both : (x : typ A') (u : e .fst .fst (pt A) ≡ x)
      (y : typ B') (v : f .fst .fst (pt B) ≡ y) → Type ℓ
    Both x u y v =
      (left X Y ∘∙ ≃∙map E.equivalence ≡ (e .fst .fst , u) ∘∙ left A B)
      × (right X Y ∘∙ ≃∙map E.equivalence ≡ (f .fst .fst , v) ∘∙ right A B)
      where
      X = typ A' , x
      Y = typ B' , y
      module E = W.Construction {A = A} {A' = X} {B = B} {B' = Y}
        (e .fst , u) (f .fst , v)

    both : Both (pt A') (e .snd) (pt B') (f .snd)
    both = J (λ x u → (y : typ B') (v : f .fst .fst (pt B) ≡ y) → Both x u y v)
      (λ y v → J (λ y v → Both _ refl y v)
        (Strict.left-square A B (e .fst) (f .fst) , Strict.right-square A B (e .fst) (f .fst)) v)
      (e .snd) (pt B') (f .snd)

  left-square = both .fst
  right-square = both .snd
