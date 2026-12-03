{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.WangFourthSlotDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorCoassociativity as Degree
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang

private
  total : (b c x y : ℕ) → 4 + ((b + (7 + suc c)) + (suc x + y)) ≡
    3 + ((2 + (4 + (b + x))) + (4 + (c + y)))
  total b c x y = solveℕ!

native-test : (b c r : ℕ) → 4 + ((b + (7 + suc c)) + Wang.At.pair-degree r) ≡
  3 + ((2 + (4 + (b + CF.twoPower (4 + r)))) + (4 + (c + CF.twoPower (5 + r))))
native-test b c r = total b c (MP.twoPower (4 + r)) (MP.twoPower (5 + r))
  ∙ cong₂ (λ x y → 3 + ((2 + (4 + (b + x))) + (4 + (c + y))))
    (Degree.twoPower-agrees (4 + r)) (Degree.twoPower-agrees (5 + r))
