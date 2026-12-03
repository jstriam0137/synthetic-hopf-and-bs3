{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseCellInclusions where

-- Identify the actual latching inclusions at the terminal, first and tail cells.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

import HopfInvariantOne.Geometry.StaircaseCellAttachment as Attachment
open Attachment using (edgeOfSlot)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Attachment.At grid
  base-enter : (i j : ℕ) (z : typ (L.L 0 i j tt)) → L.inclusion 0 i j tt .fst z ≡ z
  base-enter i j (inl x) = refl
  base-enter i j (inr x) = refl
  base-enter i j (push x u) t = doubleCompPath-filler refl (push x) refl (~ t) u

  head-enter : (n i j : ℕ) (z : typ (L.L (suc n) i j (left tt))) →
    L.inclusion (suc n) i j (left tt) .fst z ≡ K.join n i j .fst z
  head-enter n i j (inl x) = refl
  head-enter n i j (inr x) = refl
  head-enter n i j (push x u) t = doubleCompPath-filler refl (push x) refl (~ t) u

  tail-enter : (n i j : ℕ) (k : Slot n) (z : typ (L.L (suc n) i j (right k))) →
    L.inclusion (suc n) i j (right k) .fst z ≡ S.tail (suc n) i j .fst (L.inclusion n (suc i) j k .fst z)
  tail-enter n i j k (inl x) = refl
  tail-enter n i j k (inr x) = refl
  tail-enter n i j k (push x u) t = G.in-tail (suc n) i j (edgeOfSlot n k) x t u

