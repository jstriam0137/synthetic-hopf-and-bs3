{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicPermanentCycles where

-- An actual homogeneous binary word whose full cobar boundary is zero
-- is a first differential cycle. The full cochain and its genuine E₁
-- representative are both retained, with the same polynomial.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.AtomicCutFamilies as Targets
import HopfInvariantOne.Algebra.MayAtomicClassCycles as C
import HopfInvariantOne.Algebra.MayBigradedBasis as B
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigradedFirstBoundary as Calculation
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Construction (d p n : ℕ) (w : Targets.InDegree.Checked d (suc p) (suc n))
  (closed : Full.d (suc n) .fst (Targets.InDegree.raw d (suc p) (suc n) w)
          ≡ AbGroupStr.0g (Full.A (suc (suc n)) .snd)) where
  private
    k = suc p
    u = suc n
    v = suc u
    module A = May.InDegree.Associated d
    module E = C.Construction d p n
  filtered : A.F.Filtered k u .fst
  filtered = B.Positive.representative d p u (E.generator w)
  cycle : BG.Cohomology.Cycles d n .fst
  cycle = filtered .fst , kerGroup≡ (BG.discard d v) (kerGroup≡ (MN.Normalized.tests v) closed)
  class : BG.CohomologyPositive d n .fst
  class = BG.Cohomology.class d n cycle
  leading : A.FirstPagePositive k n .fst
  leading = E.class w
  leading-closed : D.InDegree.d₁ d p n .fst leading ≡ A.Cohomology.Hg.0g p u
  leading-closed = cong (A.Cohomology.class p u) (A.Cohomology.cycle≡ p u
    (Calculation.Construction.step-on-monomial d p u (E.generator w) (AbGroupStr.0g (A.F.Filtered p v .snd)) closed))
