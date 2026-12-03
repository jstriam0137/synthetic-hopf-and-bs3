{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.IteratedStableExactCouple where

-- Every page is constructed recursively from the actual derived couple.
-- The next-page equivalence is proved from the literal kernel/image
-- quotient, with its precise positive representative indices visible.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Serre.StableExactCouple using (Couple)
import HopfInvariantOne.Serre.StableExactCouple as Stable
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived
import HopfInvariantOne.Serre.DerivedStableHomology as Homology
import HopfInvariantOne.Comparison.AbstractHomology as AH

module Construction {ℓ : Level} (C : Couple 0 ℓ) where

  page : (r : ℕ) → Couple r ℓ
  page zero = C
  page (suc r) = Derived.Construction.derived (page r)

  module Page (r : ℕ) = Couple (page r)
  module P (r : ℕ) = Stable.Construction (page r)
  open P public using (differential; differential-squared-zero; complex)

  next-homology-equivalence : (r N q t : ℕ)
    → AbGroupEquiv (AH.Homology (complex r N q (suc t)))
      (Page.Layer (suc r) N (suc (r + q)) t)
  next-homology-equivalence r = Homology.Construction.next-homology-equivalence (page r)
