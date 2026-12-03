{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorQuarticRelation where

-- The ordered normalized quartic relation is an equality of the
-- existing named cohomology products, in a common internal degree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.CobarFourProductWord as Four
import HopfInvariantOne.Algebra.CubicFourthBoundary as Boundary
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named
import HopfInvariantOne.Algebra.MilnorDegreeReindex as Reindex
import HopfInvariantOne.Algebra.MilnorBoundaryEquality as Equality
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

private
  cycle-degrees : (s : ℕ) → ((1 + s) + s) + ((s + s) + (s + s)) ≡ ((1 + (s + s)) + (s + s)) + (s + s)
  cycle-degrees s = solveℕ!
  boundary-degree : (s : ℕ) → 3 · s + 1 ≡ ((1 + s) + s) + s
  boundary-degree s = solveℕ!

module At (n : ℕ) where
  j = suc n
  k = suc j
  module A = Four.Construction 0 j j j using (degree; cycle; class-computes; raw)
  module B = Four.Construction 0 n n k using (degree; cycle; class-computes; raw)
  degree = cycle-degrees (MP.twoPower n)
  module Cast = Reindex.Along.At B.degree A.degree degree 3 using (onCycles; onHomology; onHomologyHom)
  private
    d = 3 · CF.twoPower j + 1
    e : d ≡ A.degree
    e = cong (λ s → 3 · s + 1) (sym (Coassoc.twoPower-agrees j)) ∙ boundary-degree (MP.twoPower j)
    b = Reindex.Along.cochain d A.degree e 3 .fst (Boundary.Construction.explicit-source n)
    module P = AbGroupStr (Full.A 4 .snd)
  quartic : Named.word₄ 0 j j j ≡ Cast.onHomology (Named.word₄ 0 n n k)
  quartic = sym A.class-computes ∙ Equality.At.equal A.degree 3 A.cycle (Cast.onCycles B.cycle) b
    (Boundary.Construction.boundary n ∙ sym (cong₂ P._+_ A.raw B.raw))
    ∙ cong Cast.onHomology B.class-computes
