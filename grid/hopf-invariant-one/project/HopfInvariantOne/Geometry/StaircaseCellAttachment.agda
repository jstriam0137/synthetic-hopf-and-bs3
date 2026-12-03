{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseCellAttachment where

-- Attach the two arms at each diagonal vertex, using the specified grid square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Latch
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.HeadLatchingSquare as Square
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)

edgeOfSlot : (n : ℕ) → Slot n → Edges (suc n)
edgeOfSlot zero tt = left tt
edgeOfSlot (suc n) (left tt) = left tt
edgeOfSlot (suc n) (right k) = right (edgeOfSlot n k)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  module G = Edge.At grid using (module V; module P; module S; in-tail)
  module V = G.V using (Vertex; inclusion)
  module Down = G.P.V using (step; step-first; step-tail)
  module S = G.S using (first; tail)
  open Stair.Grid grid renaming (horizontal to h; vertical to v; square to χ)
  module L (n i j : ℕ) (k : Slot n) = Latch.Face grid (suc n) i j (edgeOfSlot n k) using (L; inclusion)
  module K (n i j : ℕ) = Square.At (h i (suc (suc (n + j)))) (h i (suc (n + j)))
    (S.first n (suc i) j ∘∙ v (suc i) (n + j)) (v (suc i) (suc (n + j)))
    (v i (suc (n + j))) (Down.step n (suc i) j) (S.first (suc n) (suc i) j)
    (sym (χ i (suc (n + j)))) (Down.step-first n (suc i) j) using (join; attachment; completed)

  attachment : (n i j : ℕ) (k : Slot n) → L.L n i j k →∙ V.Vertex n i j k
  attachment zero i j tt = Local.Construction.T.T.attachment grid i j , v i j .snd
  attachment (suc n) i j (left tt) = K.attachment n i j
  attachment (suc n) i j (right k) = attachment n (suc i) j k

