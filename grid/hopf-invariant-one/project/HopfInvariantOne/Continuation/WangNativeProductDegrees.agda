{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.WangNativeProductDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Algebra.WangWindowDegrees as Bounds

private
  triple : (x : ℕ) → x + (x + x) ≡ 3 · x
  triple x = solveℕ!
  grade : (b c x : ℕ) → suc (b + (7 + suc c)) + 3 · x ≡
    suc ((4 + (b + x)) + (4 + (c + (x + x))))
  grade b c x = solveℕ!

module At (b c r J : ℕ) (fits : 4 + r ≤ J) where
  j = 4 + r
  w = Bounds.cutoff J
  base = b + (7 + suc c)
  left = 2 + (b + CF.twoPower j)
  right = 2 + (c + CF.twoPower (suc j))
  total = suc ((2 + left) + (2 + right))
  shift : suc base + 3 · CF.twoPower j ≡ total
  shift = grade b c (CF.twoPower j)
  pair-fits : 3 · CF.twoPower j ≤ w
  pair-fits = subst (_≤ w) (triple (MP.twoPower j) ∙ cong (3 ·_) (Align.twoPower-agrees j))
    (Bounds.Step.pair-source r J fits)
  right-fits : suc (CF.twoPower (suc j)) ≤ w
  right-fits = subst (_≤ w) (cong suc (Align.twoPower-agrees (suc j))) (Bounds.Step.next-target r J fits)
  left-fits : CF.twoPower j ≤ w
  left-fits = subst (_≤ w) (Align.twoPower-agrees j) (Bounds.Step.source r J fits)
