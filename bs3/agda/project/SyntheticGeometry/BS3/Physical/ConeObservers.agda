{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ConeObservers where

-- Changing a graph observer preserves the complete outer radial
-- construction.  Contractibility includes the supplied edge squares,
-- so this statement makes no truncation assumption on the target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.GraphObservers as Obs
import SyntheticGeometry.BS3.Physical.OuterCone as Cone

module Graph {ℓ : Level} {N Q V E : Type ℓ} (l r : E → V)
  (tag : V → N ⊎ Q)
  (wire : (e : E) → Cone.Coordinates.Wire (tag (l e)) (tag (r e))) where
  open Cone.Coordinates {N = N} {Q = Q} using (ray; segment; Chart; Permits)
  module Observation = Obs.Maps l r (ray ∘ tag)
    (λ e → segment (tag (l e)) (tag (r e)) (wire e))
    using (Observer; map; node; edge; compare)
  open Observation public using (Observer)

  Weights : Q → Type ℓ
  Weights q = (v : V) → Chart q (tag v)
  Laws : (q : Q) → Weights q → Type ℓ
  Laws q w = (e : E) → Permits q (tag (l e)) (tag (r e)) (wire e) (w (l e)) (w (r e))
  Cones : Type ℓ
  Cones = Σ[ q ∈ Q ] Σ[ w ∈ Weights q ] Laws q w

  radial : (o : Observer) (c : Cones) (x : G.Graph V E l r)
    → Observation.map o x ≡ J.inr (c .fst)
  radial o = Cone.Graph.section l r tag wire
    (Observation.map o) (Observation.node o) (Observation.edge o)

  module Compare (a b : Observer) where
    path : a ≡ b
    path = Observation.compare a b
    homotopy : (x : G.Graph V E l r) → Observation.map a x ≡ Observation.map b x
    homotopy x k = Observation.map (path k) x

    at-node : (v : V)
      → homotopy (G.vertex v) ∙ Observation.node b v ≡ Observation.node a v
    at-node v = Square→compPath (λ k j → Observation.node (path k) v j)
      ∙ sym (rUnit (Observation.node a v))

    radius : (c : Cones) (x : G.Graph V E l r)
      → homotopy x ∙ radial b c x ≡ radial a c x
    radius c x = Square→compPath (λ k j → radial (path k) c x j)
      ∙ sym (rUnit (radial a c x))
