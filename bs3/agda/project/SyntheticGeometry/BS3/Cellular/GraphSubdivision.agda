{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.GraphSubdivision where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

module Subdivision {ℓ : Level} (D : R.Diagram ℓ) where
  open R.Diagram D using (Vertices; Edges)
  Node : Type ℓ
  Node = Vertices ⊎ Edges
  Dart : Type ℓ
  Dart = Edges × Bool
  source target : Dart → Node
  source (e , false) = inl (R.source D e)
  source (e , true) = inl (R.target D e)
  target (e , b) = inr e
  diagram : R.Diagram ℓ
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target
  Graph : Type ℓ
  Graph = R.Realization diagram

  forward : Graph → R.Realization D
  forward (G.vertex (inl v)) = G.vertex v
  forward (G.vertex (inr e)) = G.vertex (R.target D e)
  forward (G.edge (e , false) i) = G.edge e i
  forward (G.edge (e , true) i) = G.vertex (R.target D e)
  backward : R.Realization D → Graph
  backward (G.vertex v) = G.vertex (inl v)
  backward (G.edge e i) = (G.edge (e , false) ∙ sym (G.edge (e , true))) i

  forward-backward : (x : R.Realization D) → forward (backward x) ≡ x
  forward-backward (G.vertex v) = refl
  forward-backward (G.edge e i) j =
    (cong-∙ forward (G.edge (e , false)) (sym (G.edge (e , true)))
      ∙ sym (rUnit (G.edge e))) j i
  backward-forward : (x : Graph) → backward (forward x) ≡ x
  backward-forward (G.vertex (inl v)) = refl
  backward-forward (G.vertex (inr e)) = G.edge (e , true)
  backward-forward (G.edge (e , false) i) j =
    compPath-filler (G.edge (e , false)) (sym (G.edge (e , true))) (~ j) i
  backward-forward (G.edge (e , true) i) j = G.edge (e , true) (i ∧ j)

  abstract
    equivalence : Graph ≃ R.Realization D
    equivalence = isoToEquiv (iso forward backward forward-backward backward-forward)
    vertex-beta : (v : Vertices) → fst equivalence (G.vertex (inl v)) ≡ G.vertex v
    vertex-beta v = refl
