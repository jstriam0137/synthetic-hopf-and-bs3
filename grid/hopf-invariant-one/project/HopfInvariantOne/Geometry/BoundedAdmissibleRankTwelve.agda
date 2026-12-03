{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedAdmissibleRankTwelve where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
open import Cubical.Data.FinSet.Base using (card)
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model
import HopfInvariantOne.Geometry.BoundedSyntheticAdmissibleBasis as Basis
import HopfInvariantOne.Geometry.AdmissibleRankTwelveBound as Rank
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as Finite

abstract
  upper : (k D n : ℕ) (inside : suc n ≤ suc D) → Model.At.rank (2 + k) (suc n) zero-<suc ≡ 12 →
    card (_ , Finite.single (suc k) (suc n)) ≤ 4096
  upper k D n inside count = Rank.bound k D n inside count (Basis.basis k D)
