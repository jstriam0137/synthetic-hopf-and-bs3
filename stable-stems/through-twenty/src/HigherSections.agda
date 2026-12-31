{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module HigherSections where

-- The same primary coordinates work in every sphere-spectrum
-- section retaining degree s, including the section ending in s.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StemThree.FiniteFamilyBound using (Bound)
open import SpectrumCharts using (G; from-base)
open import ReadPrimary using (Primary)
open import PrimaryRange using (Estimate; along)
open import HigherBinary

module Section16 (k : ℕ) = Stem16.Along (from-base 16 k)

abstract
  upper16 : (k : ℕ) → Bound 8 (Σ[ x ∈ fst (G 16 k) ] Primary (G 16 k) x)
  upper16 = Section16.primary-bound

module Section17 (k : ℕ) = Stem17.Along (from-base 17 k)

abstract
  upper17 : (k : ℕ) → Bound 128 (Σ[ x ∈ fst (G 17 k) ] Primary (G 17 k) x)
  upper17 = Section17.primary-bound

module Section18 (k : ℕ) = Stem18.Along (from-base 18 k)

abstract
  upper18 : (k : ℕ) → Bound 64 (Σ[ x ∈ fst (G 18 k) ] Primary (G 18 k) x)
  upper18 = Section18.primary-bound

module Section19 (k : ℕ) = Stem19.Along (from-base 19 k)

abstract
  upper19 : (k : ℕ) → Bound 16 (Σ[ x ∈ fst (G 19 k) ] Primary (G 19 k) x)
  upper19 = Section19.primary-bound

  estimate20 : (k : ℕ) → Estimate (G 20 k) 3
  estimate20 k = along (invGroupEquiv (from-base 20 k)) 3 Stem20.estimate
