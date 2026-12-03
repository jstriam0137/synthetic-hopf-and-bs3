{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ProjectedConeSquare where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

-- Compose a full path of projection maps with a prescribed square.
-- The two endpoint tracks are concatenated, independently.
along : ∀ {ℓ ℓ'} {X : Pointed ℓ} {Y : Pointed ℓ'} {f g : X →∙ Y} (h : f ≡ g)
  {x y : typ X} (p : x ≡ y) {a b : typ Y} (l : g .fst x ≡ a) (r : g .fst y ≡ b)
  (q : a ≡ b) → PathP (λ t → l t ≡ r t) (cong (g .fst) p) q
  → PathP (λ t → ((λ i → h i .fst x) ∙ l) t ≡ ((λ i → h i .fst y) ∙ r) t) (cong (f .fst) p) q
along h p l r q s t j = ((λ i → h i .fst (p j)) ∙ (λ i → s i j)) t

whisk : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) {a b c d : X}
  (u : a ≡ c) (v : b ≡ d) (p : a ≡ b) (q : c ≡ d) → PathP (λ t → u t ≡ v t) p q
  → PathP (λ t → f (u t) ≡ f (v t)) (cong f p) (cong f q)
whisk f u v p q h i j = f (h i j)
