{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.WangWindowDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; ≤SumLeft; ≤SumRight; suc-≤-suc; ≤-·ˡ; ≤-^ˡ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystem using (twoPower-standard)
open import HopfInvariantOne.Algebra.MilnorCoassociativity using (twoPower-agrees)
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang

cutoff : ℕ → ℕ
cutoff J = suc (3 · twoPower J)

private
  triple : (q : ℕ) → suc (q + (q + q)) ≡ suc (3 · q)
  triple q = solveℕ!
  monotone : (i J : ℕ) → i ≤ J → twoPower i ≤ twoPower J
  monotone i J h = subst2 _≤_ (sym (twoPower-standard i)) (sym (twoPower-standard J))
    (≤-^ˡ {m = i} {n = J} {k = 1} h)

-- These are the literal internal degrees of the groups used by the two
-- product maps in WangBigradedOperations, including their common target.
module Step (r J : ℕ) (within : 4 + r ≤ J) where
  private
    module W = Wang.At r using (j; k; target-degree; next-degree; pair-degree)
    q = MP.twoPower W.j
    pair-size : W.pair-degree ≡ cutoff W.j
    pair-size = triple q ∙ cong (λ d → suc (3 · d)) (twoPower-agrees W.j)
  pair-target : W.pair-degree ≤ cutoff J
  pair-target = subst (_≤ cutoff J) (sym pair-size)
    (suc-≤-suc (≤-·ˡ {k = 3} (monotone W.j J within)))
  pair-source : q + MP.twoPower W.k ≤ cutoff J
  pair-source = ≤-trans ≤-sucℕ pair-target
  target : W.target-degree ≤ cutoff J
  target = ≤-trans (suc-≤-suc (≤SumLeft {n = q} {k = q + q})) pair-target
  next-target : W.next-degree ≤ cutoff J
  next-target = ≤-trans (suc-≤-suc (≤SumRight {n = q + q} {k = q})) pair-target
  source : q ≤ cutoff J
  source = ≤-trans ≤-sucℕ target
  next-source : MP.twoPower W.k ≤ cutoff J
  next-source = ≤-trans ≤-sucℕ next-target
