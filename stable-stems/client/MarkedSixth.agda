{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedSixth where

-- The marked sixth stable stem, including S⁸. All inputs are closed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import CayleyDicksonNuSquare public using (ν²; twice-ν²)
open import NuSquareDetection public using (nonzero)
open import StableStems.Range using (module Stem)
import StableStems.SixthRange as Range

private module Closed = Range.WithDetector nonzero

sixth-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 2) (Stem.G 6 k)
sixth-stem = Closed.chart

sixth-stem-at-one : (k : ℕ) →
  fst (fst (sixth-stem k)) (1 , tt) ≡ ST.∣ Stem.suspend 6 ν² k ∣₂
sixth-stem-at-one = Closed.image-of-one

bottom : GroupEquiv (ℤGroup/ 2) (π'Gr 13 (S₊∙ 8))
bottom = sixth-stem 0

bottom-at-one : fst (fst bottom) (1 , tt) ≡ ST.∣ ν² ∣₂
bottom-at-one = sixth-stem-at-one 0
