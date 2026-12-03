{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashStaircaseSharedFace where

-- All projected glues are relative to the *same* vertex evaluations as
-- the already constructed layer comparison with the finite smash wedge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths as Overlaps
import HopfInvariantOne.Geometry.SmashStaircaseProjections as SM
import HopfInvariantOne.Geometry.StaircaseSharedNormalForm as Grid
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
import HopfInvariantOne.Geometry.SmashFaceTransfer as Transfer
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  grid = Smash.smashGrid F G f g
  module S = SM.Construction F G f g using (layer-projection; layer-square; computes; evaluate-cell; selected-equivalence)
  module R = Grid.At grid using (form; fixed)
  module A = Overlaps.At grid using (Overlap)
  module D = Smash.Construction F G f g using (Stair)
  module E = Edge.At.Edge grid using (path; module SlotAt)
  module Endpoints = Edge.At grid using (a; b)

  module Face (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (A.Overlap n i j e)) where
    module H = E.SlotAt n i j e x k using (m; l; r)
    p = E.path n i j e x
    phi = ≃∙map (S.selected-equivalence n i j k)
    m = λ (z : typ (D.Stair n i j)) → S.layer-projection n i j k .fst (inr z)
    la = S.evaluate-cell n i j k (Edge.start n e) (Endpoints.a n i j e x)
    rb = S.evaluate-cell n i j k (Edge.end n e) (Endpoints.b n i j e x)
    L = S.computes n i j k (Edge.start n e) (Endpoints.a n i j e x)
    T = S.computes n i j k (Edge.end n e) (Endpoints.b n i j e x)
    path = cong (phi .fst) (R.form n i j k e x)
    form = sym la ∙∙ path ∙∙ rb
    private
      w : (z : typ (D.Stair n i j)) → m z ≡ phi .fst (H.m z)
      w z t = S.layer-square n i j k t .fst (inr z)

    opaque
      fixed : PathP (λ t → L t ≡ T t) (cong m p) form
      fixed = Transfer.face m H.m (phi .fst) w p H.l H.r (R.form n i j k e x) (R.fixed n i j k e x) la rb
