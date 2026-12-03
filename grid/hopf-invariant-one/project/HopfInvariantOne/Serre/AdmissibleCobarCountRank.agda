{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleCobarCountRank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite
import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as Binary
import HopfInvariantOne.Serre.AdmissibleCobarHilbert as Hilbert

-- Both enumerations use the same finite ordinal, namely the rank of
-- the upper homogeneous polynomial piece computed by the binary basis.
module At (k D d : ℕ) (bound : d ≤ suc D) where
  private module H = Hilbert.At.In k D d bound using (module H; module M; equivalence)
  polynomial : isFinOrd H.M.Mons
  polynomial = EquivPresIsFinOrd (Binary.At.binary-index (2 + k) d zero-<suc)
    (Finite.At.enumeration (2 + k) d zero-<suc)
  cobar : isFinOrd H.H.Bidegrees
  cobar = EquivPresIsFinOrd (invEquiv H.equivalence) polynomial
  cardinality : cobar .fst ≡ Finite.At.rank (2 + k) d zero-<suc
  cardinality = refl
