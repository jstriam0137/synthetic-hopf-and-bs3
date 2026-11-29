{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.GraphGroupoid where

-- A graph with discrete edges and an actual path to each vertex is a
-- retract of the bouquet on its edges.  The edge homotopy is the full
-- native double-composition filler; no truncation is added to the graph.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Relation.Nullary
import Cubical.HITs.Bouquet.Base as B
import Cubical.HITs.Bouquet.Discrete as D
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as G

module Graph {ℓ : Level} {V E : Type ℓ} (l r : E → V)
  (discrete : Discrete E) (origin : G.Graph V E l r)
  (paths : (v : V) → origin ≡ G.vertex v) where
  collapse : G.Graph V E l r → B.Bouquet E
  collapse (G.vertex v) = B.base
  collapse (G.edge e i) = B.loop e i

  restore : B.Bouquet E → G.Graph V E l r
  restore B.base = origin
  restore (B.loop e i) =
    (paths (l e) ∙∙ G.edge e ∙∙ sym (paths (r e))) i

  retract : (x : G.Graph V E l r) → restore (collapse x) ≡ x
  retract (G.vertex v) = paths v
  retract (G.edge e i) j =
    doubleCompPath-filler (paths (l e)) (G.edge e)
      (sym (paths (r e))) (~ j) i

  graph-is-groupoid : isGroupoid (G.Graph V E l r)
  graph-is-groupoid = isOfHLevelRetract 3 collapse restore retract
    (D.isGroupoidBouquet discrete)

merely-paths : {ℓ : Level} {V E : Type ℓ} (l r : E → V)
  (discrete : Discrete E) (origin : G.Graph V E l r)
  → PT.∥ ((v : V) → origin ≡ G.vertex v) ∥₁
  → isGroupoid (G.Graph V E l r)
merely-paths l r discrete origin = PT.rec isPropIsGroupoid
  (Graph.graph-is-groupoid l r discrete origin)
