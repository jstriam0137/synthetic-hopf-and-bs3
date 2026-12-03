{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.SteenrodSource.Cubical.Foundations.Univalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence public

EquivJ>_ : ∀ {ℓ ℓ'} {A : Type ℓ} {P : (B : Type ℓ) → A ≃ B → Type ℓ'}
           → P A (idEquiv A)
           → (B : Type ℓ) (e : A ≃ B) → P B e
EquivJ>_ {A = A} {P = P} p∙ B e =
  subst (P B)
    (λ i → fst e , isPropIsEquiv _ (snd (invEquiv (invEquiv e))) (snd e) i)
    (EquivJ (λ A e → P A (invEquiv e))
      (subst (P A)
        (λ i → (idfun A)
              , isPropIsEquiv _
                  (idIsEquiv A) (snd (invEquiv (idEquiv A))) i) p∙)
      (invEquiv e))

