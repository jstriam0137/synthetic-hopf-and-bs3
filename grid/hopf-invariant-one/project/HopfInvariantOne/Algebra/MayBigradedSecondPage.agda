{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedSecondPage where

-- The actual E₂ short complex assembled directly from the checked
-- internally graded normalized E₁ groups and actual connecting d₁.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D

module InDegree (d : ℕ) where
  private E₁ = May.InDegree.Associated.FirstPagePositive d
  complex : (p n : ℕ) → H.ShortComplex ℓ-zero
  complex p n .H.ShortComplex.Incoming = E₁ (suc (suc p)) n
  complex p n .H.ShortComplex.Middle = E₁ (suc p) (suc n)
  complex p n .H.ShortComplex.Outgoing = E₁ p (suc (suc n))
  complex p n .H.ShortComplex.incoming = D.InDegree.d₁ d (suc p) n
  complex p n .H.ShortComplex.outgoing = D.InDegree.d₁ d p (suc n)
  complex p n .H.ShortComplex.square-zero = D.InDegree.d₁-squared d p n
  module Page (p n : ℕ) = H.Construction (complex p n)
