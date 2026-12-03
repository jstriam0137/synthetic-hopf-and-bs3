{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleJoinPageProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.FinSet.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinPageSizes as Sizes
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Params
import HopfInvariantOne.Serre.AdmissibleCobarPageProduct as Capacity
import HopfInvariantOne.Serre.AdmissibleCobarRowBudget as Budget
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite

-- Positive row r uses the homogeneous normalized cobar in bidegree
-- (r,t) with r+t=d. Geometric rows beyond d and the vertex row in
-- positive total degree are automatically contractible.
module At (B : Type₀) (b₀ : B) (m k D n : ℕ) (inside : suc n ≤ suc D) where
  d = suc n
  private module N = Budget.At k D d inside using (normalized-size)
  normalized-size : ℕ → ℕ → ℕ
  normalized-size = N.normalized-size

  module From (parameters : ∀ s t → s + t ≤ suc d → (u : Params.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
    (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
    module W = Join.At.With B b₀ m n ℤ/2 parameters detect using (base-finite; upper; page-row; row-product; page-product)
    private module Geom = Sizes.At.From B b₀ m n parameters detect using (size; vertex; vacant; folds)
    open Geom using (size; vertex; vacant; folds) public
    private module Sum = Capacity.At.From k D d inside m size vertex vacant using (PerRow; budget)
    PerRow : Type₀
    PerRow = Sum.PerRow
    page-bound : PerRow → W.page-product ≤ 2 ^ Finite.At.rank (2 + k) d zero-<suc
    page-bound input = subst (_≤ 2 ^ Finite.At.rank (2 + k) d zero-<suc) (sym (folds 0 m)) (Sum.budget input)

    upper : PerRow → card (_ , W.base-finite) ≤ 2 ^ Finite.At.rank (2 + k) d zero-<suc
    upper input = ≤-trans {k = card (_ , W.base-finite)} {m = W.page-product} {n = 2 ^ Finite.At.rank (2 + k) d zero-<suc} W.upper (page-bound input)
