{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMIteratedSecondaryShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Realization)
import HopfInvariantOne.Geometry.FiniteEMSingleLoopBoundary as Single
import HopfInvariantOne.Geometry.IteratedHeterogeneousSecondaryShift as Shift

module At {X : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates} (R : Realization X L₀ L₁ L₂ L₃ L₄) where
  private
    module T = Realization R using (tower; observations₁; observations₂; observations₃; observations₄)
    module S = Shift.At T.tower using (Boundaries; Steps; module From)
    squares : (r n : ℕ) → S.Boundaries r n
    squares r n = Single.At.looped T.observations₁ r (2 + n) , Single.At.looped T.observations₂ r (suc n) ,
      Single.At.looped T.observations₃ r (suc n) , Single.At.looped T.observations₄ r n
    steps : (r n : ℕ) → S.Steps r n
    steps zero n = tt
    steps (suc r) n = squares r n , steps r (suc n)
  chosen-steps : (r n : ℕ) → S.Steps r n
  chosen-steps = steps
  module AtDegree (r n : ℕ) = S.From r n (steps r n) using (sourceHomologyMap; targetHomologyMap; d2-naturality-hom)
