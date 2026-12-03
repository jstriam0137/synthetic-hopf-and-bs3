{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentMayWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Words
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift

private
  lower-degree : (u : ℕ) → 1 · (u + u) + (1 · u + 0) ≡ 3 · u
  lower-degree u = solveℕ!
  upper-degree : (u : ℕ) → 3 · u + (3 · u + 0) ≡ 3 · (u + u)
  upper-degree u = solveℕ!

module At (m : ℕ) where
  j = suc m
  d = 3 · twoPower j
  low high : Words.Word 2
  low = (0 , suc j) , (0 , j) , tt
  high = (1 , m) , (1 , m) , tt
  module Lower = Lift.Construction d 2 2 low (lower-degree (twoPower j)) refl
  module Upper = Lift.Construction d 6 2 high (upper-degree (twoPower m)) refl

