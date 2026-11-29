{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.DirectedIncidence where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

module Oriented {ℓ : Level} (V E D : Type ℓ) (corner : D → V) (side : D → E) (bit : D → Bool)
  (corner-is-equiv : isEquiv (λ d → corner d , bit d))
  (side-is-equiv : isEquiv (λ d → side d , bit d)) where
  Node : Type ℓ
  Node = V ⊎ E
  corner-bit : D ≃ (V × Bool)
  corner-bit = (λ d → corner d , bit d) , corner-is-equiv
  side-bit : D ≃ (E × Bool)
  side-bit = (λ d → side d , bit d) , side-is-equiv
  outgoing : Node → D
  outgoing (inl v) = invEq corner-bit (v , true)
  outgoing (inr e) = invEq side-bit (e , false)
  outgoing-corner : (v : V) → corner (outgoing (inl v)) ≡ v
  outgoing-corner v = cong fst (secEq corner-bit (v , true))
  outgoing-side : (e : E) → side (outgoing (inr e)) ≡ e
  outgoing-side e = cong fst (secEq side-bit (e , false))
  starts : (v : V) → bit (outgoing (inl v)) ≡ true
  starts v = cong snd (secEq corner-bit (v , true))
  stops : (e : E) → bit (outgoing (inr e)) ≡ false
  stops e = cong snd (secEq side-bit (e , false))
  choose : D → Bool → Node
  choose d true = inl (corner d)
  choose d false = inr (side d)
  origin : D → Node
  origin d = choose d (bit d)
  outgoing-origin : (d : D) → outgoing (origin d) ≡ d
  outgoing-origin d with bit d | inspect bit d
  ... | true | [ p ]ᵢ = cong (invEq corner-bit) (λ i → corner d , p (~ i)) ∙ retEq corner-bit d
  ... | false | [ p ]ᵢ = cong (invEq side-bit) (λ i → side d , p (~ i)) ∙ retEq side-bit d
  origin-outgoing : (v : Node) → origin (outgoing v) ≡ v
  origin-outgoing (inl v) = cong (choose (outgoing (inl v))) (starts v) ∙ cong inl (outgoing-corner v)
  origin-outgoing (inr e) = cong (choose (outgoing (inr e))) (stops e) ∙ cong inr (outgoing-side e)
  abstract
    outgoing-is-equiv : isEquiv outgoing
    outgoing-is-equiv = snd (isoToEquiv (iso outgoing origin outgoing-origin origin-outgoing))
  outgoing-equiv : Node ≃ D
  outgoing-equiv = outgoing , outgoing-is-equiv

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

  module Labels = R.Relabel relabelled-diagram incidence-diagram (idEquiv Node) outgoing-equiv
    (λ _ → refl) (λ _ → refl)
  module Endpoints = R.Relabel directed-diagram reversed-diagram (idEquiv Node) (idEquiv Node)
    (λ { (inl v) → cong inl (sym (outgoing-corner v)) ; (inr e) → cong inr (sym (outgoing-side e)) })
    (λ { (inl v) → refl ; (inr e) → refl })

  abstract
    directed-chart : R.Realization directed-diagram ≃ R.Realization incidence-diagram
    directed-chart = compEquiv Endpoints.equivalence (compEquiv reverse-equiv Labels.equivalence)
    directed-vertex : (v : Node) → fst directed-chart (G.vertex v) ≡ G.vertex v
    directed-vertex v = cong (λ x → fst Labels.equivalence (reverse-forward x)) (Endpoints.vertex-beta v)
      ∙ Labels.vertex-beta v
