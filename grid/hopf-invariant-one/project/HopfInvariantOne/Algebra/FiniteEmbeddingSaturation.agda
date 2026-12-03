{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteEmbeddingSaturation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
open import Cubical.Data.FinSet.Cardinality using (card+; card↪Inequality')
open import Cubical.Data.Nat using (suc; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; <-irrefl)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.HITs.PropositionalTruncation as PT

saturate : (X Y : FinSet ℓ-zero) (f : X .fst → Y .fst)
  → (∀ a b → f a ≡ f b → a ≡ b)
  → card Y ≤ card X → isSurjection f
saturate X Y f mono small y with isFinSet→Dec∥∥ (isFinSetFiber X Y f y)
... | yes hit = hit
... | no missing = E.rec (<-irrefl (≤-trans larger small))
  where
  add : X .fst ⊎ Unit → Y .fst
  add (inl x) = f x
  add (inr tt) = y
  distinct : ∀ {v w} → add v ≡ add w → v ≡ w
  distinct {inl a} {inl b} e = cong inl (mono a b e)
  distinct {inl a} {inr tt} e = E.rec (missing PT.∣ a , e ∣₁)
  distinct {inr tt} {inl a} e = E.rec (missing PT.∣ a , sym e ∣₁)
  distinct {inr tt} {inr tt} _ = refl
  total = (_ , isFinSet⊎ X (Unit , isFinSetUnit))
  larger : suc (card X) ≤ card Y
  larger = subst (_≤ card Y) (card+ X (Unit , isFinSetUnit) ∙ +-suc (card X) 0 ∙ cong suc (+-zero (card X)))
    (card↪Inequality' total Y add (injEmbedding (isFinSet→isSet (Y .snd)) distinct))
