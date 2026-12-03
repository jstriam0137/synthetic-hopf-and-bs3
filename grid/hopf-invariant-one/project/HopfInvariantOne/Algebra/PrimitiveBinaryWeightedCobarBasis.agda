{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWeightedCobarBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights as Weights
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarCohomology as Cobar
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Select
import HopfInvariantOne.Comparison.Homology as HC

-- The explicit count-vector basis intertwines weight projection on
-- cochains with selection of count vectors of the same internal weight.
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightBasisAction as Act
import HopfInvariantOne.Algebra.CochainFixedEquivalence as Fixed

module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  open Act.At n ks s q public
  weight-equivalence : Iso (Σ[ x ∈ S.Total .fst ] S.select keep .fst x ≡ x)
    (Σ[ h ∈ H.Homology .fst ] Map.onHomology h ≡ h)
  weight-equivalence = Fixed.At.fixed (AbGroupStr.is-set (S.Total .snd)) H.Hg.is-set (B.count-basis .fst)
    (S.select keep .fst) Map.onHomology commute
