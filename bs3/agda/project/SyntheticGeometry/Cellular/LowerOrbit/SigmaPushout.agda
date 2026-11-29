{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.Cellular.LowerOrbit.SigmaPushout where

-- The total of a fibrewise pushout is the pushout of the actual totals.
-- Both directions preserve every point and gluing path literally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.CapGluing as G

module Bipartite {ℓ : Level} {L R E : Type ℓ}
  (left : E → L) (right : E → R) where
  Graph : Type ℓ
  Graph = G.Graph (L Sum.⊎ R) E (λ e → Sum.inl (left e)) (λ e → Sum.inr (right e))
  to-pushout : Graph → P.Pushout left right
  to-pushout (G.vertex (Sum.inl x)) = P.inl x
  to-pushout (G.vertex (Sum.inr y)) = P.inr y
  to-pushout (G.edge e i) = P.push e i
  from-pushout : P.Pushout left right → Graph
  from-pushout (P.inl x) = G.vertex (Sum.inl x)
  from-pushout (P.inr y) = G.vertex (Sum.inr y)
  from-pushout (P.push e i) = G.edge e i
  pushout-section : (z : P.Pushout left right) → to-pushout (from-pushout z) ≡ z
  pushout-section (P.inl _) = refl
  pushout-section (P.inr _) = refl
  pushout-section (P.push _ _) = refl
  pushout-retraction : (z : Graph) → from-pushout (to-pushout z) ≡ z
  pushout-retraction (G.vertex (Sum.inl _)) = refl
  pushout-retraction (G.vertex (Sum.inr _)) = refl
  pushout-retraction (G.edge _ _) = refl
  equivalence : Graph ≃ P.Pushout left right
  equivalence = isoToEquiv (iso to-pushout from-pushout pushout-section pushout-retraction)

module Family {ℓB ℓL ℓR ℓE : Level} {B : Type ℓB}
  (L : B → Type ℓL) (R : B → Type ℓR) (E : B → Type ℓE)
  (left : (b : B) → E b → L b) (right : (b : B) → E b → R b) where
  total-left : Σ B E → Σ B L
  total-left (b , e) = b , left b e
  total-right : Σ B E → Σ B R
  total-right (b , e) = b , right b e
  to-pushout : (Σ[ b ∈ B ] P.Pushout (left b) (right b)) → P.Pushout total-left total-right
  to-pushout (b , P.inl x) = P.inl (b , x)
  to-pushout (b , P.inr y) = P.inr (b , y)
  to-pushout (b , P.push e i) = P.push (b , e) i
  from-pushout : P.Pushout total-left total-right → Σ[ b ∈ B ] P.Pushout (left b) (right b)
  from-pushout (P.inl (b , x)) = b , P.inl x
  from-pushout (P.inr (b , y)) = b , P.inr y
  from-pushout (P.push (b , e) i) = b , P.push e i
  pushout-section : (z : P.Pushout total-left total-right) → to-pushout (from-pushout z) ≡ z
  pushout-section (P.inl _) = refl
  pushout-section (P.inr _) = refl
  pushout-section (P.push _ _) = refl
  pushout-retraction : (z : Σ[ b ∈ B ] P.Pushout (left b) (right b)) → from-pushout (to-pushout z) ≡ z
  pushout-retraction (b , P.inl _) = refl
  pushout-retraction (b , P.inr _) = refl
  pushout-retraction (b , P.push _ _) = refl
  equivalence : (Σ[ b ∈ B ] P.Pushout (left b) (right b)) ≃ P.Pushout total-left total-right
  equivalence = isoToEquiv (iso to-pushout from-pushout pushout-section pushout-retraction)
