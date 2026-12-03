{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleRankTwelveBound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
open import Cubical.Data.FinSet.Base using (FinSet; card)
import HopfInvariantOne.Geometry.EMAdmissibleRankStep as R
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as F
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as M

abstract
  bound : (k D n : ℕ) (ok : suc n ≤ suc D) → M.At.rank (2 + k) (suc n) zero-<suc ≡ 12 →
    R.At.Previous k D n ok → card (_ , F.single (suc k) (suc n)) ≤ 4096
  bound k D n ok twelve prior = subst (λ r → card (_ , F.single (suc k) (suc n)) ≤ 2 ^ r) twelve (R.At.upper k D n ok prior)
