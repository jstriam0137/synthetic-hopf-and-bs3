{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.EquatorRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt; isSetUnit)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

union-zero : {ℓ : Level} {S : Type ℓ} (a b : C.cap_label S)
  → C.union a b ≡ inr tt → (a ≡ inr tt) × (b ≡ inr tt)
union-zero (inl s) b h = Empty.rec (Sum.⊎Path.inl≢inr s tt h)
union-zero (inr tt) b h = refl , h

module Restrict {ℓ : Level} {S : Type ℓ} (set-S : isSet S)
  (original : P.Presentation ℓ) (set-vertices : isSet (P.Presentation.Vertex original))
  (color : P.Presentation.Vertex original → C.cap_label S)
  (edge-compatible : (e : P.Presentation.Edge original)
    → C.compatible (color (P.Presentation.source original e)) (color (P.Presentation.target original e)))
  (chamber-meets-cap : (t : P.Presentation.Triangle original)
    → C.meets_cap (color (P.Presentation.source original (P.Presentation.first original t)))
      (color (P.Presentation.target original (P.Presentation.first original t)))
      (color (P.Presentation.target original (P.Presentation.last original t)))) where
  open P.Presentation original
  module Caps = C.Sorted set-S original set-vertices color edge-compatible chamber-meets-cap

  RawEdges : Type ℓ
  RawEdges = Σ[ e ∈ Edge ] ((color (source e) ≡ inr tt) × (color (target e) ≡ inr tt))

  raw-source raw-target : RawEdges → Caps.Vertices.zero
  raw-source (e , p , q) = source e , p
  raw-target (e , p , q) = target e , q

  raw-diagram : R.Diagram ℓ
  R.Vertices raw-diagram = Caps.Vertices.zero
  R.Edges raw-diagram = RawEdges
  R.source raw-diagram = raw-source
  R.target raw-diagram = raw-target

  colored-diagram : R.Diagram ℓ
  R.Vertices colored-diagram = Caps.Vertices.zero
  R.Edges colored-diagram = Caps.Edges.zero
  R.source colored-diagram = Caps.left
  R.target colored-diagram = Caps.right

  color-set : isSet (C.cap_label S)
  color-set = isSet⊎ set-S isSetUnit

  to-colored : RawEdges → Caps.Edges.zero
  to-colored (e , p , q) = e , cong₂ C.union p q

  from-colored : Caps.Edges.zero → RawEdges
  from-colored (e , h) = e , union-zero (color (source e)) (color (target e)) h

  edge-equivalence : RawEdges ≃ Caps.Edges.zero
  edge-equivalence = isoToEquiv (iso to-colored from-colored
    (λ x → Σ≡Prop (λ e → color-set _ _) refl)
    (λ x → Σ≡Prop (λ e → isProp× (color-set _ _) (color-set _ _)) refl))

  module Labels = R.Relabel raw-diagram colored-diagram (idEquiv _) edge-equivalence
    (λ e → Σ≡Prop (λ v → color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → color-set _ _) refl)

  abstract
    equivalence : R.Realization raw-diagram ≃ Caps.Equator
    equivalence = Labels.equivalence

    relabel-beta : (x : R.Realization raw-diagram)
      → Labels.equivalence .fst x ≡ equivalence .fst x
    relabel-beta x = refl

    vertex-beta : (v : Caps.Vertices.zero) → fst equivalence (G.vertex v) ≡ G.vertex v
    vertex-beta = Labels.vertex-beta

    relabel-vertex : (v : Caps.Vertices.zero)
      → relabel-beta (G.vertex v) ∙ vertex-beta v ≡ Labels.vertex-beta v
    relabel-vertex v = sym (lUnit (Labels.vertex-beta v))
