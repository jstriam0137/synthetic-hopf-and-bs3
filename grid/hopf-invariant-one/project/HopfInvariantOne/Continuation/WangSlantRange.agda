{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.WangSlantRange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-≤; ≤-refl; ≤-trans; ≤SumRight)
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Geometry.WangCommonSphereWindow as Window

-- Use the common Hopf tower for both factors. Its left sphere has
-- room for the entire weight cutoff even after a right slant.
module At (n j : ℕ) (degree : 2 + n ≡ CF.twoPower j) where
  private module W = Window.At n j degree
  double-room : W.D + W.D ≤ W.b
  double-room = subst (λ q → suc (3 · q) + suc (3 · q) ≤ W.b) degree
    (134 , solveℕ!)
  module Shift (r : ℕ) (fits : r ≤ W.D) where
    private
      enough : W.D + r ≤ W.b
      enough = ≤-trans (≤-+-≤ ≤-refl fits) double-room
    base = enough .fst + W.D
    room : W.D ≤ base
    room = ≤SumRight
    restores : base + r ≡ W.b
    restores = sym (+-assoc (enough .fst) W.D r) ∙ enough .snd
