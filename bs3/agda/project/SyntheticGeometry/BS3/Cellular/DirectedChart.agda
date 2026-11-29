{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.DirectedChart where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphCoordinateEquivalence as C

-- The same incidence graph, with an explicit map on its vertices and edges.
-- Equivalence evidence is proved by ordinary fibrant univalence.
module Chart {ℓ : Level} (V E D : Type ℓ) (corner : D → V) (side : D → E)
  (out : (V ⊎ E) ≃ D)
  (outgoing-corner : (v : V) → corner (fst out (inl v)) ≡ v)
  (outgoing-side : (e : E) → side (fst out (inr e)) ≡ e) where
  Node : Type ℓ
  Node = V ⊎ E
  outgoing : Node → D
  outgoing = fst out
  outgoing-equiv : Node ≃ D
  outgoing-equiv = out
  next : Node → Node
  next (inl v) = inr (side (outgoing (inl v)))
  next (inr e) = inl (corner (outgoing (inr e)))
  incidence-diagram : R.Diagram ℓ
  R.Vertices incidence-diagram = Node
  R.Edges incidence-diagram = D
  R.source incidence-diagram d = inl (corner d)
  R.target incidence-diagram d = inr (side d)
  relabelled-diagram : R.Diagram ℓ
  R.Vertices relabelled-diagram = Node
  R.Edges relabelled-diagram = Node
  R.source relabelled-diagram x = inl (corner (outgoing x))
  R.target relabelled-diagram x = inr (side (outgoing x))
  reversed-diagram : R.Diagram ℓ
  R.Vertices reversed-diagram = Node
  R.Edges reversed-diagram = Node
  R.source reversed-diagram (inl v) = inl (corner (outgoing (inl v)))
  R.source reversed-diagram (inr e) = inr (side (outgoing (inr e)))
  R.target reversed-diagram (inl v) = inr (side (outgoing (inl v)))
  R.target reversed-diagram (inr e) = inl (corner (outgoing (inr e)))
  directed-diagram : R.Diagram ℓ
  R.Vertices directed-diagram = Node
  R.Edges directed-diagram = Node
  R.source directed-diagram x = x
  R.target directed-diagram = next

  reverse-forward : R.Realization reversed-diagram → R.Realization relabelled-diagram
  reverse-forward (G.vertex x) = G.vertex x
  reverse-forward (G.edge (inl v) i) = G.edge (inl v) i
  reverse-forward (G.edge (inr e) i) = G.edge (inr e) (~ i)
  reverse-backward : R.Realization relabelled-diagram → R.Realization reversed-diagram
  reverse-backward (G.vertex x) = G.vertex x
  reverse-backward (G.edge (inl v) i) = G.edge (inl v) i
  reverse-backward (G.edge (inr e) i) = G.edge (inr e) (~ i)
  reverse-section : (x : R.Realization relabelled-diagram) → reverse-forward (reverse-backward x) ≡ x
  reverse-section (G.vertex x) = refl
  reverse-section (G.edge (inl v) i) = refl
  reverse-section (G.edge (inr e) i) = refl
  reverse-retraction : (x : R.Realization reversed-diagram) → reverse-backward (reverse-forward x) ≡ x
  reverse-retraction (G.vertex x) = refl
  reverse-retraction (G.edge (inl v) i) = refl
  reverse-retraction (G.edge (inr e) i) = refl
  reverse-equiv : R.Realization reversed-diagram ≃ R.Realization relabelled-diagram
  reverse-equiv = isoToEquiv (iso reverse-forward reverse-backward reverse-section reverse-retraction)

  module Labels = C.Relabel relabelled-diagram incidence-diagram (idEquiv Node) outgoing-equiv
    (λ _ → refl) (λ _ → refl)
  module Endpoints = C.Relabel directed-diagram reversed-diagram (idEquiv Node) (idEquiv Node)
    (λ { (inl v) → cong inl (sym (outgoing-corner v)) ; (inr e) → cong inr (sym (outgoing-side e)) })
    (λ { (inl v) → refl ; (inr e) → refl })

  directed-chart : R.Realization directed-diagram ≃ R.Realization incidence-diagram
  directed-chart = compEquiv Endpoints.equivalence (compEquiv reverse-equiv Labels.equivalence)
  directed-vertex : (v : Node) → fst directed-chart (G.vertex v) ≡ G.vertex v
  directed-vertex v = refl
