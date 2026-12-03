{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseFourthCycles where

-- The two original normalized cocycles and their actual E₂ leading
-- cycles at (4,3*2^j+1,4).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.AtomicPermanentCycles as P
import HopfInvariantOne.Algebra.MayAtomicClassCycles as C

module Construction (r : ℕ) where
  private
    d = Words.Construction.d r
    first = Words.Construction.First.checked r
    second = Words.Construction.Second.checked r
    full₁ = Words.Construction.uncut₁ r
    full₂ = Words.Construction.uncut₂ r
    module E = E₂.InDegree.Page d 3 2
  abstract
    firstRawCycle secondRawCycle : BG.Cohomology.Cycles d 3 .fst
    firstRawCycle = P.Construction.cycle d 3 3 first full₁
    secondRawCycle = P.Construction.cycle d 3 3 second full₂
    firstCycle secondCycle : E.Cycles .fst
    firstCycle = P.Construction.leading d 3 3 first full₁ , P.Construction.leading-closed d 3 3 first full₁
    secondCycle = P.Construction.leading d 3 3 second full₂ , P.Construction.leading-closed d 3 3 second full₂
    first-representative : firstCycle .fst ≡ C.Construction.class d 3 3 first
    first-representative = refl
    second-representative : secondCycle .fst ≡ C.Construction.class d 3 3 second
    second-representative = refl
