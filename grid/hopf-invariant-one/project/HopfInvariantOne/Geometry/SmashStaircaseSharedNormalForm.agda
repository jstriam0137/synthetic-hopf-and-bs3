{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashStaircaseSharedNormalForm where

-- All projected glues are relative to the *same* vertex evaluations as
-- the already constructed layer comparison with the finite smash wedge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.SmashStaircaseProjections as SM
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.SmashStaircaseLayers as Layers
import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths as Overlaps
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

import HopfInvariantOne.Geometry.SmashStaircaseSharedFace as FaceProof

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  grid = Smash.smashGrid F G f g
  module S = SM.Construction F G f g using (expected; selected; selected-equivalence)
  module A = Overlaps.At grid using (Overlap)
  module R = Edge.At grid using (a; b)
  module Cells = Layers.Construction F G f g using (cell-equivalence)

  module Face = FaceProof.At.Face F G f g using (m; L; T; p; form; fixed)

  miss-left : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (x : typ (A.Overlap n i j e)) → S.expected n i j k (Edge.start n e) (R.a n i j e x) ≡ pt (S.selected n i j k)
  miss-left (Pair.head e) i j x = refl
  miss-left (Pair.past k) i j x = refl
  miss-left (Pair.later m) i j x = miss-left m (suc i) j x
  miss-right : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (x : typ (A.Overlap n i j e)) → S.expected n i j k (Edge.end n e) (R.b n i j e x) ≡ pt (S.selected n i j k)
  miss-right (Pair.head e) i j x = refl
  miss-right (Pair.past k) i j x = refl
  miss-right (Pair.later m) i j x = miss-right m (suc i) j x

  zero-face : {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ)
    (x : typ (A.Overlap n i j e)) →
    PathP (λ t → miss-left m i j x t ≡ miss-right m i j x t) (Face.form n i j k e x) refl
  zero-face (Pair.head {n = n} e) i j x = ∙∙lCancel (Cells.cell-equivalence i (suc (n + j)) .snd)
  zero-face (Pair.past {n = n} k) i j x = ∙∙lCancel (S.selected-equivalence n (suc (suc i)) j k .snd)
  zero-face (Pair.later m) i j x = zero-face m (suc i) j x
