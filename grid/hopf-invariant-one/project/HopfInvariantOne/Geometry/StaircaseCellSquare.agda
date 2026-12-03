{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseCellSquare where

-- Compare the two composites on each entire latching pushout, including its glue.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

import HopfInvariantOne.Geometry.StaircaseCellAttachment as Attachment
open Attachment using (edgeOfSlot) public

import HopfInvariantOne.Geometry.StaircaseCellInclusions as Inclusions

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Attachment.At grid public
  open Inclusions.At grid

  commutes : (n i j : ℕ) (k : Slot n) (z : typ (L.L n i j k)) →
    Down.step n i j .fst (L.inclusion n i j k .fst z) ≡ V.inclusion n i j k .fst (attachment n i j k .fst z)
  commutes zero i j tt z = cong (Down.step 0 i j .fst) (base-enter i j z)
    ∙ funExt⁻ (Local.Construction.underlying-step grid i j) z
  commutes (suc n) i j (left tt) z = cong (Down.step (suc n) i j .fst) (head-enter n i j z) ∙ K.completed n i j z
  commutes (suc n) i j (right k) z = cong (Down.step (suc n) i j .fst) (tail-enter n i j k z)
    ∙ (λ t → Down.step-tail n i j t .fst (L.inclusion n (suc i) j k .fst z))
    ∙ cong (S.tail n i j .fst) (commutes n (suc i) j k z)
