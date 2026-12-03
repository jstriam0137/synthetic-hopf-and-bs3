{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereTopBit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen

module At (p : ℕ) where
  private module T = Gen.Top p
  H = coHomRedGr p ℤ/2 T.S
  abstract
    reads : (v : H .fst) (b : Bool) → b ≡ binary .fst .fst (T.read v) →
      v ≡ Bit.Scalar.scale H b T.generator
    reads v false h = isoFunInjective T.coordinate _ _ (isoFunInjective (equivToIso (binary .fst)) _ _
      (sym h ∙ sym (cong (binary .fst .fst) T.read-zero)))
    reads v true h = isoFunInjective T.coordinate _ _ (isoFunInjective (equivToIso (binary .fst)) _ _
      (sym h ∙ sym (cong (binary .fst .fst) T.read-one)))
