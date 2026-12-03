{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PrimaryReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inr)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HSpaceCoherence
  using (RawHSpace; forget-unit-coherence)
open import HopfInvariantOne.Algebra.PrimaryArithmetic using (PowerOfTwo)
import HopfInvariantOne.Geometry.PrimaryReductionFromSquares as ConditionalPrimary
import HopfInvariantOne.SteenrodSource.TotalAdem as ActualAdem
import HopfInvariantOne.Conditional as Assembly

module FromRaw (n : ℕ) (h : RawHSpace (S₊∙ (suc n))) where
  module P = ConditionalPrimary.FromRaw n h
  module A = ActualAdem.Construction P.Geometric.attachment

  degree-is-power : PowerOfTwo (2 + n)
  degree-is-power = P.degree-is-power A.laws

-- Unconditional primary restriction for the actual pinned sphere and
-- H-space definitions. Only the secondary restriction on the exponent
-- remains; this is not the final 0,1,3,7 classification.
sphere-degree-plus-one-is-power : (n : ℕ) → HSpace (S₊∙ n) → PowerOfTwo (suc n)
sphere-degree-plus-one-is-power zero h = 0 , refl
sphere-degree-plus-one-is-power (suc n) h = FromRaw.degree-is-power n (forget-unit-coherence h)

primary-reduction : Assembly.PrimaryReduction
primary-reduction .Assembly.PrimaryReduction.primary n h =
  PT.∣ inr (sphere-degree-plus-one-is-power n h) ∣₁
