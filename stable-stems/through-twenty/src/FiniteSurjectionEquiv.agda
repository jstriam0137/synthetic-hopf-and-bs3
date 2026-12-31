{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteSurjectionEquiv where

-- A surjection between equinumerous finite sets is an equivalence.
-- Finite choice only supplies a truncated section, sufficient since
-- being an equivalence is a proposition.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv; fiber; retEq; invEq)
open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
import Cubical.HITs.PropositionalTruncation as T
open import FiniteSurjections using (self; finite; Injective)

module At {A B : Type₀} (fin : isFinSet A) (a : isSet A) (b : isSet B)
    (e : A ≃ B) (f : A → B) (onto : isSurjection f) where
  private
    abstract
      mono : Injective (fst e)
      mono x y p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y
    module Section (w : (x : A) → fiber f (fst e x)) where
      g : A → A
      g = λ x → fst (w x)
      abstract
        inj : Injective g
        inj x y q = mono x y (sym (snd (w x)) ∙ cong f q ∙ snd (w y))
        full : isSurjection g
        full = self (finite fin) g inj
        cancel : Injective f
        cancel x y p = T.rec2 (a x y) (λ { (v , t) (u , r) → sym t
          ∙ cong g (mono v u (sym (snd (w v)) ∙ cong f t ∙ p ∙ sym (cong f r) ∙ snd (w u)))
          ∙ r }) (full x) (full y)
  abstract
    equiv : isEquiv f
    equiv = T.rec (isPropIsEquiv f)
      (λ h → isEmbedding×isSurjection→isEquiv (injEmbedding b (Section.cancel h _ _) , onto))
      (choice (_ , fin) (λ x → fiber f (fst e x)) (λ x → onto (fst e x)))
