{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashLatchingArms where

-- Compute the two nonincident vertex homotopies and identify their restrictions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
import HopfInvariantOne.Geometry.SmashStaircaseSharedNormalForm as Shape
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Vertices
import HopfInvariantOne.Geometry.SmashStaircaseProjections as Projections
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  module H = Shape.At F G f g using (grid; module Face; miss-left; miss-right; zero-face)
  grid = H.grid
  module S = Projections.Construction F G f g using (expected; selected; computes; layer-projection)
  module V = Vertices.Construction grid using (Vertex)
  module Gd = Edge.At grid using (a; b)
  module A = Shape.At.A F G f g using (Overlap)
  module Down = Vertical.Construction grid using (step)
  module St = Stair.Construction grid using (Stair)

  left-zero : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (u : typ (V.Vertex n i j (Edge.start n e))) → S.expected n i j k (Edge.start n e) u ≡ pt (S.selected n i j k)
  left-zero (Pair.head e) i j u = refl
  left-zero (Pair.past k) i j u = refl
  left-zero (Pair.later m) i j u = left-zero m (suc i) j u
  right-zero : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (w : typ (V.Vertex n i j (Edge.end n e))) → S.expected n i j k (Edge.end n e) w ≡ pt (S.selected n i j k)
  right-zero (Pair.head e) i j w = refl
  right-zero (Pair.past k) i j w = refl
  right-zero (Pair.later m) i j w = right-zero m (suc i) j w

  left-agrees : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (x : typ (A.Overlap n i j e)) → H.miss-left m i j x ≡ left-zero m i j (Gd.a n i j e x)
  left-agrees (Pair.head e) i j x = refl
  left-agrees (Pair.past k) i j x = refl
  left-agrees (Pair.later m) i j x = left-agrees m (suc i) j x
  right-agrees : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (x : typ (A.Overlap n i j e)) → H.miss-right m i j x ≡ right-zero m i j (Gd.b n i j e x)
  right-agrees (Pair.head e) i j x = refl
  right-agrees (Pair.past k) i j x = refl
  right-agrees (Pair.later m) i j x = right-agrees m (suc i) j x

