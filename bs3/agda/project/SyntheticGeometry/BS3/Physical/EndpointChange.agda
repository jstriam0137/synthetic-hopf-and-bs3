{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.EndpointChange where

-- Naturality of an entire chosen mark under a stationary source point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

reading : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′}
  (f g : X → Y) (h : (x : X) → f x ≡ g x) {x y : X}
  (p : x ≡ y) (q : f x ≡ f y) → cong f p ≡ q
  → h x ∙ cong g p ≡ q ∙ h y
reading f g h {y = y} p q fixed =
  sym (Square→compPath (λ i j → h (p i) j))
  ∙ cong (_∙ h y) fixed
