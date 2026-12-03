{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerAllSourceCells where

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
import HopfInvariantOne.Geometry.SmashInnerTensorInitial as Initial
import HopfInvariantOne.Geometry.SmashInnerTensorSuccessor as Successor
import HopfInvariantOne.Geometry.SmashProjectedTailBoundary as Tail

after : (n : ℕ) → Slot n → Slot (suc n)
after zero tt = right tt
after (suc n) (left tt) = right (left tt)
after (suc n) (right a) = right (after n a)

touches : (n : ℕ) (a : Slot n) → Incidence.Touch (suc n) (after n a) (Attachment.edgeOfSlot n a)
touches zero tt = Incidence.after
touches (suc n) (left tt) = Incidence.after
touches (suc n) (right a) = Incidence.inner (touches n a)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  module I (i j : ℕ) = Initial.At F G f g i j using (module K; module T; source; boundary)
  module H (n i j : ℕ) = Successor.At F G f g n i j using (module K; module T; source; boundary)
  module B (n i j : ℕ) (a : Slot n) = Cells.At.Vertex F G f g n i j a (after n a) using (attach; projection; module B)
  module S = Cells.At.O.S F G f g using (selected)

  tensor : (n i j : ℕ) (a : Slot n) → cofib∙ (B.attach n i j a .fst) →∙ Susp∙ (typ (S.selected (suc n) i j (after n a)))
  tensor zero i j tt = suspFun∙ ((I.T.a i j ∘∙ I.T.q i j) .fst) ∘∙ (I.K.bdy i j ∘∙ ≃∙map (I.source i j .fst))
  tensor (suc n) i j (left tt) = suspFun∙ ((H.T.a n i j ∘∙ H.T.q n i j) .fst) ∘∙ (H.K.bdy n i j ∘∙ ≃∙map (H.source n i j .fst))
  tensor (suc n) i j (right a) = tensor n (suc i) j a

  boundary : (n i j : ℕ) (a : Slot n) → B.B.projected n i j a ≡ tensor n i j a
  boundary zero i j tt = I.boundary i j
  boundary (suc n) i j (left tt) = H.boundary n i j
  boundary (suc n) i j (right a) = Tail.At.boundary F G f g n i j a (after n a) ∙ boundary n (suc i) j a
