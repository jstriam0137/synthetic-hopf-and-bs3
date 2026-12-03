{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashLatchingZero where

-- Extend the two nonincident arm nulls and their shared filler across the latching pushout.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

import HopfInvariantOne.Geometry.SmashLatchingArms as Arms
import HopfInvariantOne.Geometry.SmashLatchingIntersection as Intersection

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  open Arms.At F G f g public

  module Cell {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ) where
    open Intersection.At.Cell F G f g m i j public
    null : (z : typ L.L) → total .fst z ≡ pt X
    null (inl u) = l u
    null (inr w) = r w
    null (push x s) t = On.glue x t s
    null-pointed : total ≡ const∙ L.L X
    null-pointed = constantPointed≡ total (funExt null)
