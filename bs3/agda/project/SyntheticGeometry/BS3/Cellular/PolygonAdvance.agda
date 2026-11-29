{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.PolygonAdvance where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; zero; suc)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W

module Advance {ℓ : Level} (X : Type ℓ) (setX : isSet X) (next : X → X) where
  open W.Walk X next public
  diagram : R.Diagram ℓ
  R.Vertices diagram = X
  R.Edges diagram = X
  R.source diagram x = x
  R.target diagram = next

  iterate : ℕ → X → X
  iterate zero x = x
  iterate (suc n) x = iterate n (next x)
  commute : (n : ℕ) (x : X) → iterate n (next x) ≡ next (iterate n x)
  commute zero x = refl
  commute (suc n) x = commute n (next x)
  vertex-path : (n : ℕ) (x : X) → advance n (G.vertex x) ≡ G.vertex (iterate n x)
  vertex-path zero x = refl
  vertex-path (suc n) x = vertex-path n (next x)

  on-graph : (h : X → X) → ((x : X) → h (next x) ≡ next (h x)) → F.Morphism diagram diagram
  F.vertices (on-graph h c) = h
  F.edges (on-graph h c) = h
  F.left (on-graph h c) x = refl
  F.right (on-graph h c) = c

  step-comparison : (z : Polygon) → step z ≡ F.realize (on-graph next (λ _ → refl)) z
  step-comparison (G.vertex x) = refl
  step-comparison (G.edge x i) j = doubleCompPath-filler refl (G.edge (next x)) refl j i

  graph-iteration : ℕ → Polygon → Polygon
  graph-iteration n = F.realize (on-graph (iterate n) (commute n))
  chain : (n : ℕ) (z : Polygon)
    → graph-iteration (suc n) z ≡ graph-iteration n (F.realize (on-graph next (λ _ → refl)) z)
  chain n z = F.relabel setX (on-graph (iterate (suc n)) (commute (suc n)))
      (F.compose (on-graph next (λ _ → refl)) (on-graph (iterate n) (commute n)))
      (λ _ → refl) (λ _ → refl) z
    ∙ F.realize-compose (on-graph next (λ _ → refl)) (on-graph (iterate n) (commute n)) z
  chain-vertex : (n : ℕ) (x : X) → chain n (G.vertex x) ≡ refl
  chain-vertex n x = sym (rUnit refl)

  realized-iteration : (n : ℕ) (z : Polygon) → advance n z ≡ graph-iteration n z
  realized-iteration zero z = sym (F.realize-identity diagram z)
  realized-iteration (suc n) z = realized-iteration n (step z)
    ∙ cong (graph-iteration n) (step-comparison z) ∙ sym (chain n z)

  abstract
    realized-iteration-vertex : (n : ℕ) (x : X)
      → realized-iteration n (G.vertex x) ≡ vertex-path n x
    realized-iteration-vertex zero x = refl
    realized-iteration-vertex (suc n) x =
      cong₂ (λ p q → p ∙ refl ∙ sym q)
        (realized-iteration-vertex n (next x)) (chain-vertex n x)
      ∙ cong (vertex-path n (next x) ∙_) (sym (rUnit refl))
      ∙ sym (rUnit (vertex-path n (next x)))

  realized-relabel : (n : ℕ) (h : X → X) (c : (x : X) → h (next x) ≡ next (h x))
    → ((x : X) → iterate n x ≡ h x) → (z : Polygon) → advance n z ≡ F.realize (on-graph h c) z
  realized-relabel n h c p z = realized-iteration n z
    ∙ F.relabel setX (on-graph (iterate n) (commute n)) (on-graph h c) p p z

  abstract
    realized-relabel-vertex : (n : ℕ) (h : X → X) (c : (x : X) → h (next x) ≡ next (h x))
      (p : (x : X) → iterate n x ≡ h x) (x : X)
      → realized-relabel n h c p (G.vertex x) ≡ vertex-path n x ∙ cong G.vertex (p x)
    realized-relabel-vertex n h c p x = cong (_∙ cong G.vertex (p x)) (realized-iteration-vertex n x)
