{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaCongruence where

-- Changing representatives of all three homotopy classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HigherStems.Toda using (module Bracket)
open ST using (∣_∣₂)

module At {A B C D : Pointed₀}
  (f f′ : C →∙ D) (g g′ : B →∙ C) (h h′ : A →∙ B) where
  module X = Bracket f g h
  module Y = Bracket f′ g′ h′

  abstract
    along : f ≡ f′ → ∣ g ∣₂ ≡ ∣ g′ ∣₂ → h ≡ h′ →
      (x : X.Classes) → X.Member x → Y.Member x
    along p q r x m = T.rec T.squash₁ (λ u →
      transport (λ i → Bracket.Member (p i) (u i) (r i) x) m)
      (Iso.fun ST.PathIdTrunc₀Iso q)

    respects : ∣ f ∣₂ ≡ ∣ f′ ∣₂ → ∣ g ∣₂ ≡ ∣ g′ ∣₂ → ∣ h ∣₂ ≡ ∣ h′ ∣₂ →
      (x : X.Classes) → X.Member x → Y.Member x
    respects p q r x m = T.rec2 T.squash₁ (λ a c → along a q c x m)
      (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso r)
