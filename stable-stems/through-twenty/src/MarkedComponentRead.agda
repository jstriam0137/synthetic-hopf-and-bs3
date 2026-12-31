{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedComponentRead where

-- Eliminate a marked component into a set. A representative with
-- the given property need only admit a reading, provided every
-- reading at that representative has the same value.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import MarkedComponent

module On {A S : Type} (P R : A → Type) (level : isSet S)
    (exists : (a : A) → P a → T.∥ R a ∥₁)
    (value : (a : A) → R a → S)
    (unique : (a : A) (s t : R a) → value a s ≡ value a t) where
  module At (m : MarkedComponent.On.Marked P) where
    private
      Input = Σ[ a ∈ A ] (∣ a ∣₂ ≡ fst m) × R a
      read : Input → S
      read (a , _ , p) = value a p
      abstract
        same : (u v : Input) → read u ≡ read v
        same (a , e , p) (b , d , q) = T.rec (level (value a p) (value b q))
          (λ h → cong (λ z → value (fst z) (snd z))
            (ΣPathP {A = λ _ → A} {B = λ _ → R} {x = a , p} {y = b , subst R h p}
              (h , toPathP refl)) ∙ unique b (subst R h p) q)
          (Iso.fun ST.PathIdTrunc₀Iso (e ∙ sym d))
        possible : T.∥ Input ∥₁
        possible = T.rec T.squash₁ (λ { (a , e , s) → T.map
          (λ p → a , e , p) (exists a s) }) (snd m)
    abstract
      chosen : S
      chosen = T.rec→Set level read same possible
      computes : (a : A) → ∣ a ∣₂ ≡ fst m → (r : R a) → chosen ≡ value a r
      computes a e r = cong (T.rec→Set level read same) (T.squash₁ possible T.∣ a , e , r ∣₁)
