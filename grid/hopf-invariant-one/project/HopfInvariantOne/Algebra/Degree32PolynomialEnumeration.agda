{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree32PolynomialEnumeration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Order
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite
import HopfInvariantOne.Algebra.Degree16AdmissibleList as List16
import HopfInvariantOne.Algebra.Degree32PolynomialLabels as Labels
open import HopfInvariantOne.Algebra.AdmissibleMonomialCardinal using (rank-of)

rank-twelve : Finite.At.rank 16 32 zero-<suc ≡ 12
rank-twelve = rank-of 16 32 zero-<suc (12 , isoToEquiv (compIso (invIso Labels.labels) List16.positions))
