{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleRankStep where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-reflexive; ≤-sucℕ; ≤-trans; ≤SumRight; pred-≤-pred; zero-<suc)
open import Cubical.Data.FinSet.Base using (card; isFinSet; isPropIsFinSet)
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Prior
import HopfInvariantOne.Geometry.EMAdmissibleRowEquation as Native
import HopfInvariantOne.Geometry.FiniteEMAdmissibleUpper as Upper
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as Finite
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model

module At (k D n : ℕ) (inside : suc n ≤ suc D) where
  Previous = Prior.At.Previous k D
  private module U = Upper.At k D n inside using (m; Comparison; upper)
  private
    cutoff : (q t : ℕ) → q + t ≡ n → t ≤ D
    cutoff q t same = ≤-trans {k = t} {m = n} {n = D}
      (subst (t ≤_) same (≤SumRight {n = t} {k = q})) (pred-≤-pred inside)
  rows : Previous → U.Comparison
  rows prior q t room total finite = Native.row k D (suc n) inside prior U.m q t room (cutoff q t total) finite

  -- The previous level provides its bounded polynomial coordinates.
  -- All color, finiteness, normalization and page estimates are internal.
  upper : Previous → card (_ , Finite.single (suc k) (suc n)) ≤ 2 ^ Model.At.rank (2 + k) (suc n) zero-<suc
  upper prior = U.upper (rows prior)

