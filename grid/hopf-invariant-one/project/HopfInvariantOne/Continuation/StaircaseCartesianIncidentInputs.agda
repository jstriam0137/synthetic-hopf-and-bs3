{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianIncidentInputs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to first; inr to later)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Continuation.StaircaseCartesianSlotReads as Read
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (R : AbGroup ℓ-zero) (d n i j : ℕ) where
  private
    r = suc (n + j)
    m = suc (suc n)
    module S = Slot.At F G f g
    module L = Layers.At F G f g
    module W = Wedge.At.On L.grid R d m i j
    module H = Read.At F G f g R d
    pull : {A B : Pointed₀} → A →∙ B → coHomRed d R B → coHomRed d R A
    pull = coHomFun∙ d
  abstract
    right : (z : coHomRed d R (S.layer m i j)) →
      pull (S.cell i (suc r)) (W.values z (first tt)) ≡ pull (S.raw 0 m i j) z
    right z = H.Cell.reads i (suc r) (W.values z (first tt)) ∙ sym (H.reads 0 m i j z)
    left : (z : coHomRed d R (S.layer m i j)) →
      pull (S.cell (suc i) r) (W.values z (later (first tt))) ≡ pull (S.raw 1 (suc n) i j) z
    left z = H.Cell.reads (suc i) r (W.values z (later (first tt))) ∙ sym (H.reads 1 (suc n) i j z)
