{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedComponent where

-- A component with a merely realizable predicate can be sent along
-- a map on realizations without choosing a realization. It suffices
-- to compare the values over each individual point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

module On {A : Type} (P : A → Type) where
  Witness : ∥ A ∥₂ → Type
  Witness x = Σ[ a ∈ A ] (∣ a ∣₂ ≡ x) × P a
  Marked = Σ[ x ∈ ∥ A ∥₂ ] T.∥ Witness x ∥₁
  at : (a : A) → P a → Marked
  at a p = ∣ a ∣₂ , T.∣ a , refl , p ∣₁

module Along {A B : Type} (P : A → Type) (Q : B → Type)
    (f : (a : A) → P a → B) (ok : (a : A) (p : P a) → Q (f a p))
    (same : (a : A) (p q : P a) → ∣ f a p ∣₂ ≡ ∣ f a q ∣₂) where
  private module L = On P using (Marked; Witness)
  private module R = On Q using (Marked)
  module At (m : L.Marked) where
    private
      X = L.Witness (fst m)
      read : X → ∥ B ∥₂
      read (a , _ , p) = ∣ f a p ∣₂
      abstract
        agree : (s t : X) → read s ≡ read t
        agree (a , e , p) (b , d , q) = T.rec (squash₂ _ _) (λ h →
          cong (λ z → ∣ f (fst z) (snd z) ∣₂) (ΣPathP {A = λ _ → A} {B = λ _ → P} {x = a , p} {y = b , subst P h p}
            (h , toPathP refl)) ∙ same b (subst P h p) q)
          (Iso.fun ST.PathIdTrunc₀Iso (e ∙ sym d))
    value : ∥ B ∥₂
    value = T.rec→Set squash₂ read agree (snd m)
    abstract
      computes : (a : A) → ∣ a ∣₂ ≡ fst m → (p : P a) → value ≡ ∣ f a p ∣₂
      computes a e p = cong (T.rec→Set squash₂ read agree) (T.squash₁ (snd m) T.∣ a , e , p ∣₁)
    result : R.Marked
    result = value , T.map (λ { (a , e , p) → f a p , sym (computes a e p) , ok a p }) (snd m)
