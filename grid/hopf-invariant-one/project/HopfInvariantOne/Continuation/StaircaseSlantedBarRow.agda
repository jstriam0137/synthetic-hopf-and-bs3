{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSlantedBarRow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.SphericalPullbackBarRows as Slant

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (p m : ℕ) where
  private
    module S = Slot.At F G f g
    X = S.layer (suc p) 0 0
    Y = S.CF p
    q = suc m
  module Along (v : S₊∙ q →∙ S.CG 1) = Slant.At Y (S.CG 1) X (S.one p) m v using (module From)
