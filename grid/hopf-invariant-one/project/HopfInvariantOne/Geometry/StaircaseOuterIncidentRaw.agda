{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseOuterIncidentRaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Latching
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseSharedNormalForm as Form
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Vert

module Raw {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  module P = Proj.Construction grid using (selected; layer-projection)
  module V = Vert.Construction grid using (computes)
  module L = Latching.Face grid (suc n) i j (left tt) using (L; inclusion)
  open Stair.Grid grid
  m = suc (n + j)
  middle = cofib (horizontal i m .fst)
  target = P.selected (suc n) i j (left tt)

  -- The exterior vertex retains the horizontal cofiber; the arm at
  -- the other end of the overlap goes to the cone apex.
  collapse : typ L.L → middle
  collapse (inl x) = inr x
  collapse (inr x) = inl tt
  collapse (push x t) = push x (~ t)

  enter : middle → typ target
  enter (inl tt) = inl tt
  enter (inr x) = inr (inr x)
  enter (push x t) = push (inr x) t

  opaque
    factor : (z : typ L.L) → P.layer-projection (suc n) i j (left tt) .fst (inr (L.inclusion .fst z))
      ≡ enter (collapse z)
    factor (inl x) = V.computes (suc n) i j (left tt) (left tt) x
    factor (inr x) = V.computes (suc n) i j (left tt) (right (Edge.firstSlot n)) x
    factor (push x t) u = Form.At.fixed grid (suc n) i j (left tt) (left tt) x u t
