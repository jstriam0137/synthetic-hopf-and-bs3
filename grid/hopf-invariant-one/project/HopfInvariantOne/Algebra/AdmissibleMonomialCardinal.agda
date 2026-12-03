{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleMonomialCardinal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as Binary
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite

abstract
  rank-of : ∀ n d (p : 0 < n) (e : isFinOrd (Binary.At.Monomials n d p)) → Finite.At.rank n d p ≡ e .fst
  rank-of n d p e = cong fst (isPropIsFinSet
    (EquivPresIsFinSet (Binary.At.binary-index n d p) (isFinOrd→isFinSet (Finite.At.enumeration n d p)))
    (isFinOrd→isFinSet e))
