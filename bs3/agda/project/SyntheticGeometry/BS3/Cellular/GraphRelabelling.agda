{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.GraphRelabelling where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G

record Diagram (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Vertices Edges : Type ℓ
    source target : Edges → Vertices
open Diagram public

Realization : {ℓ : Level} → Diagram ℓ → Type ℓ
Realization D = G.Graph (Vertices D) (Edges D) (source D) (target D)

module Relabel {ℓ : Level} (D E : Diagram ℓ)
  (vertices : Vertices D ≃ Vertices E) (edges : Edges D ≃ Edges E)
  (left : (e : Edges D) → fst vertices (source D e) ≡ source E (fst edges e))
  (right : (e : Edges D) → fst vertices (target D e) ≡ target E (fst edges e)) where

  source-path : PathP (λ i → ua edges i → ua vertices i) (source D) (source E)
  source-path = ua→ (λ e → ua-gluePath vertices (left e))
  target-path : PathP (λ i → ua edges i → ua vertices i) (target D) (target E)
  target-path = ua→ (λ e → ua-gluePath vertices (right e))

  diagram-path : D ≡ E
  Vertices (diagram-path i) = ua vertices i
  Edges (diagram-path i) = ua edges i
  source (diagram-path i) = source-path i
  target (diagram-path i) = target-path i

  abstract
    equivalence : Realization D ≃ Realization E
    equivalence = pathToEquiv (cong Realization diagram-path)

    transport-beta : (x : Realization D)
      → transport (cong Realization diagram-path) x ≡ equivalence .fst x
    transport-beta x = refl

    vertex-beta : (v : Vertices D) → fst equivalence (G.vertex v) ≡ G.vertex (fst vertices v)
    vertex-beta v = fromPathP (λ i → G.vertex {V = Vertices (diagram-path i)}
      {E = Edges (diagram-path i)} {l = source (diagram-path i)} {r = target (diagram-path i)}
      (ua-gluePath vertices {x = v} refl i))

    vertex-transport : (v : Vertices D)
      → transport-beta (G.vertex v) ∙ vertex-beta v
        ≡ fromPathP (λ i → G.vertex {V = Vertices (diagram-path i)}
          {E = Edges (diagram-path i)} {l = source (diagram-path i)} {r = target (diagram-path i)}
          (ua-gluePath vertices {x = v} refl i))
    vertex-transport v = sym (lUnit (vertex-beta v))
