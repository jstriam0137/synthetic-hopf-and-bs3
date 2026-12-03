{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.PositiveCupWhitehead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→pres∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)
import HopfInvariantOne.Geometry.FiniteCupWhitehead as W

-- On a connected source, a comparison of positive homotopy groups
-- suffices to embed into the target's base component.
criterion : (d : ℕ) {A B : Pointed₀} (f : A →∙ B) →
  ((a : typ A) → PT.∥ pt A ≡ a ∥₁) →
  isOfHLevel (suc (suc (suc d))) (typ A) → isOfHLevel (suc (suc (suc d))) (typ B) →
  ((k : ℕ) → k ≤ d → isEquiv (ST.map (lift-map (suc k) f .fst))) → isEmbedding (f .fst)
criterion d {A} {B} f conn source target test a b = PT.rec2 (isPropIsEquiv {A = a ≡ b} {B = f .fst a ≡ f .fst b} (cong (f .fst)))
  (λ p q → transport (λ i → isEquiv {A = p i ≡ q i} (cong (f .fst))) base) (conn a) (conn b)
  where
  loops = W.criterion d (Ω→ f) (isOfHLevelPath' (suc (suc d)) source _ _) (isOfHLevelPath' (suc (suc d)) target _ _)
    compPathrEquiv (λ x → sym (lUnit x)) (λ x → compPathrEquiv (Ω→ f .fst x)) (λ x y → Ω→pres∙ f y x) test
  base : isEquiv {A = pt A ≡ pt A} (cong (f .fst))
  base = W.remove-path (f .fst) (pt A) (f .snd) loops
