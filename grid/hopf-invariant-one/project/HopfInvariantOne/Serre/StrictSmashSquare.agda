{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.StrictSmashSquare where

-- The actual interchange square for the strict smash maps, proved on
-- every pushout constructor, including the two-dimensional overlap.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→refl_; _⋀∙→refl_)

module Construction {ℓ : Level} {A B : Pointed ℓ} {C D : Type ℓ}
  (f : typ A → C) (g : typ B → D) where

  horizontal-before : A ⋀∙ B →∙ (C , f (pt A)) ⋀∙ B
  horizontal-before = f ⋀∙→refl (λ x → x)

  horizontal-after : A ⋀∙ (D , g (pt B)) →∙ (C , f (pt A)) ⋀∙ (D , g (pt B))
  horizontal-after = f ⋀∙→refl (λ x → x)

  vertical-before : A ⋀∙ B →∙ A ⋀∙ (D , g (pt B))
  vertical-before = (λ x → x) ⋀∙→refl g

  vertical-after : (C , f (pt A)) ⋀∙ B →∙ (C , f (pt A)) ⋀∙ (D , g (pt B))
  vertical-after = (λ x → x) ⋀∙→refl g

  raw-square : (x : A ⋀ B)
    → horizontal-after .fst (vertical-before .fst x)
      ≡ vertical-after .fst (horizontal-before .fst x)
  raw-square (inl x) = refl
  raw-square (inr x) = refl
  raw-square (push (inl x) i) = refl
  raw-square (push (inr x) i) = refl
  raw-square (push (push x j) i) = refl

  pointed-square : horizontal-after ∘∙ vertical-before ≡ vertical-after ∘∙ horizontal-before
  pointed-square = ΣPathP (funExt raw-square , refl)
