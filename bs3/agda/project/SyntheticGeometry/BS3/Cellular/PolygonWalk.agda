{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.PolygonWalk where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G

module Walk {ℓ : Level} (X : Type ℓ) (next : X → X) where
  Polygon : Type ℓ
  Polygon = G.Graph X X (λ x → x) next
  step : Polygon → Polygon
  step (G.vertex x) = G.vertex (next x)
  step (G.edge x i) = G.edge (next x) i
  step-path : (y : Polygon) → y ≡ step y
  step-path (G.vertex x) = G.edge x
  step-path (G.edge x i) j = compPath→Square
    {p = G.edge x} {q = G.edge (next x)} {r = G.edge x} {s = G.edge (next x)} refl j i
  advance : ℕ → Polygon → Polygon
  advance zero y = y
  advance (suc n) y = advance n (step y)
  walk : (n : ℕ) (y : Polygon) → y ≡ advance n y
  walk zero y = refl
  walk (suc n) y = step-path y ∙ walk n (step y)

module DependentEquivalence {ℓ ℓP : Level} {B : Type ℓ} (P : B → Type ℓP) where
  abstract
    precompose-is-equiv : {A : Type ℓ} (e : A ≃ B)
      → isEquiv (λ (h : (b : B) → P b) (a : A) → h (fst e a))
    precompose-is-equiv = EquivJ
      (λ A e → isEquiv (λ (h : (b : B) → P b) (a : A) → h (fst e a)))
      (snd (idEquiv ((b : B) → P b)))
  precompose : {A : Type ℓ} (e : A ≃ B)
    → ((b : B) → P b) ≃ ((a : A) → P (fst e a))
  precompose e = (λ h a → h (fst e a)) , precompose-is-equiv e
  induction : {A : Type ℓ} (e : A ≃ B) → ((a : A) → P (fst e a)) → (b : B) → P b
  induction e = invEq (precompose e)
  beta : {A : Type ℓ} (e : A ≃ B) (h : (a : A) → P (fst e a)) (a : A)
    → induction e h (fst e a) ≡ h a
  beta e h a = cong (λ f → f a) (secEq (precompose e) h)

module Signed {ℓ : Level} (X C : Type ℓ) (next : X → X) (n : ℕ)
  (e : Walk.Polygon X next ≃ C) (a : C → C)
  (opposite : (z : Walk.Polygon X next) → fst e (Walk.advance X next n z) ≡ a (fst e z)) where
  module D = DependentEquivalence (λ y → y ≡ a y)
  raw : (z : Walk.Polygon X next) → fst e z ≡ a (fst e z)
  raw z = cong (fst e) (Walk.walk X next n z) ∙ opposite z
  signed-walk : (y : C) → y ≡ a y
  signed-walk = D.induction e raw
  signed-walk-at : (z : Walk.Polygon X next) → signed-walk (fst e z) ≡ raw z
  signed-walk-at = D.beta e raw
