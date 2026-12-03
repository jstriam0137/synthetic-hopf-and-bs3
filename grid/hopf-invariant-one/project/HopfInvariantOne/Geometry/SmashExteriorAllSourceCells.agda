{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorAllSourceCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.StaircaseCellAttachment as Attachment
import HopfInvariantOne.Geometry.StaircaseIncidence as Incidence
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.SmashProjectedTailBoundary as Tail
import HopfInvariantOne.Geometry.SmashExteriorTensorBoundary as Exterior

before : (n : ℕ) → Slot n → Slot (suc n)
before zero tt = left tt
before (suc n) (left tt) = left tt
before (suc n) (right a) = right (before n a)

touches : (n : ℕ) (a : Slot n) → Incidence.Touch (suc n) (before n a) (Attachment.edgeOfSlot n a)
touches zero tt = Incidence.before
touches (suc n) (left tt) = Incidence.before
touches (suc n) (right a) = Incidence.inner (touches n a)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  module H (n i j : ℕ) = Exterior.At F G f g n i j using (module C; module T; cell; boundary)
  module B (n i j : ℕ) (a : Slot n) = Cells.At.Vertex F G f g n i j a (before n a) using (attach; projection; module B)
  module S = Cells.At.O.S F G f g using (selected)

  head : (n i j : ℕ) → cofib∙ (H.C.B.attach n i j n i j .fst) →∙ Susp∙ (typ (S.selected (suc n) i j (left tt)))
  head n i j = suspFun∙ (H.C.K.q n i j n i j .fst) ∘∙ ((H.T.back n i j ∘∙ H.T.boundary n i j) ∘∙ ≃∙map (H.cell n i j))

  tensor : (n i j : ℕ) (a : Slot n) → cofib∙ (B.attach n i j a .fst) →∙ Susp∙ (typ (S.selected (suc n) i j (before n a)))
  tensor zero i j tt = head zero i j
  tensor (suc n) i j (left tt) = head (suc n) i j
  tensor (suc n) i j (right a) = tensor n (suc i) j a

  boundary : (n i j : ℕ) (a : Slot n) → B.B.projected n i j a ≡ tensor n i j a
  boundary zero i j tt = H.boundary zero i j
  boundary (suc n) i j (left tt) = H.boundary (suc n) i j
  boundary (suc n) i j (right a) = Tail.At.boundary F G f g n i j a (before n a) ∙ boundary n (suc i) j a
