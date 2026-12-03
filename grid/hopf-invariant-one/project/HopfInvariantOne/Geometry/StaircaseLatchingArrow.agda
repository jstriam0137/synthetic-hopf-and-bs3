{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLatchingArrow where
-- The two arms adjacent to a given staircase overlap and their
-- specified map to the actual staircase, including the intervening glue.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Ed
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)

module Face {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) (e : Edges n) where
  module G = Ed.At grid
  module V = G.V
  module P = G.P
  module A = G.A
  U = V.Vertex n i j (Ed.start n e)
  W = V.Vertex n i j (Ed.end n e)
  ab = G.a n i j e
  ba = G.b n i j e
  L : Pointed ℓ
  L = Pushout ab ba , inl (pt U)
  l = V.inclusion n i j (Ed.start n e)
  r = V.inclusion n i j (Ed.end n e)
  inclusion : L →∙ P.S.Stair n i j
  inclusion .fst (inl u) = l .fst u
  inclusion .fst (inr w) = r .fst w
  inclusion .fst (push x t) = G.Edge.path n i j e x t
  inclusion .snd = l .snd
