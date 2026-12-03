{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseBasedHeadCone where
-- Actual projections compute on the first vertex-cone with both sides
-- fixed: the specified point path of the projection at the cone apex
-- and the globally specified vertex homotopy at the other end.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Vertex
import HopfInvariantOne.Geometry.StaircaseLayerProjections as LP
import HopfInvariantOne.Geometry.SplitProjectionTracks as Tracks
import HopfInvariantOne.Geometry.PointedConeTrackNormalization as Norm

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module V = Vertex.Construction grid
  module P = V.P
  module S = P.S
  module N = P.Next n i j
  module K = Tracks.At (h i (suc (suc (n + j)))) (h i (suc (n + j)))
    (S.first n (suc i) j ∘∙ v (suc i) (n + j)) (v (suc i) (suc (n + j)))
    (v i (suc (n + j))) (P.V.step n (suc i) j) (S.first (suc n) (suc i) j)
    (sym (square i (suc (n + j)))) (P.V.step-first n (suc i) j)

  module First (x : typ (D i (suc (suc (n + j))))) where
    y = v i (suc (n + j)) .fst x
    module H = K.Head x
    p = H.p
    proj = P.layer-projection (suc n) i j (left tt)
    tip = V.computes (suc n) i j (left tt) (left tt) y
    path = sym K.left-trailer ∙∙ H.q ∙∙ refl
    incident : PathP (λ t → proj .snd t ≡ tip t) (cong (proj .fst) p) path
    incident = Norm.change N.first-projection p (N.Q.left-normal-form (inl y)) path H.left

    module Later (k : LP.Slot n) where
      proj-k = P.layer-projection (suc n) i j (right k)
      prev = P.layer-projection n (suc i) j k
      tip-k = V.computes (suc n) i j (right k) (left tt) y
      nonincident : PathP (λ t → proj-k .snd t ≡ tip-k t) (cong (proj-k .fst) p) refl
      nonincident = Norm.post-changed-zero prev N.Q.right-projection proj-k (N.tail-projection k) p
        (N.Q.right-normal-form (inl y)) H.right
