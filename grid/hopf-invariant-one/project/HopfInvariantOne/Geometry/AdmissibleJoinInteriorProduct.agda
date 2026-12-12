{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleJoinInteriorProduct where

-- For each interior bidegree (suc q , t) on the diagonal d = suc n,
-- compare the geometric row with its normalized cobar model. The two
-- exterior cases already have size one by ColoredJoinPageSizes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _^_; injSuc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-<suc; ≤-reflexive; ≤<-trans; suc-≤-suc; ≤SumLeft; ≤-trans)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
import HopfInvariantOne.Geometry.ColoredJoinPageSizes as Sizes
import HopfInvariantOne.Geometry.ColoredJoinPageRowDegree as Row
import HopfInvariantOne.Serre.AdmissibleCobarPageProduct as Capacity
import HopfInvariantOne.Serre.AdmissibleCobarRowBudget as Budget
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite

module At (B : Type₀) (b₀ : B) (m k D n : ℕ) (inside : suc n ≤ suc D) (colors : suc (suc n) < m)
  (parameters : ∀ s t → s + t ≤ suc (suc n) → (u : P.Label m s) →
    isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
  (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
  private
    d = suc n
    normal = Budget.At.normalized-size k D d inside
    module G = Sizes.At.From B b₀ m n parameters detect using (row; size; folds; vertex; vacant)
    module Sum = Capacity.At.From k D d inside m G.size G.vertex G.vacant using (PerRow; budget)
    module W = Join.At.With B b₀ m n ℤ/2 parameters detect using (base-finite; page-product; upper)

  module R (q t : ℕ) = Row.At B b₀ m q t using (native; read-row)

  Comparison : Type₀
  Comparison = (q t : ℕ) → suc (suc q) < m → q + t ≡ n →
    (w : isFinSet (R.native q t)) → card (R.native q t , w) ≡ normal q t

  rows : Comparison → Sum.PerRow
  rows input q t present sum = R.read-row q t n (injSuc sum) (G.row (suc q) .snd)
    (normal q t) λ w → ≤-reflexive (input q t room (injSuc sum) w)
    where
    room : suc (suc q) < m
    room = ≤<-trans (suc-≤-suc (subst (suc q ≤_) sum (≤SumLeft {n = suc q} {k = t}))) colors

  private
    limit = 2 ^ Finite.At.rank (2 + k) d zero-<suc

    page-bound : Comparison → W.page-product ≤ limit
    page-bound input = subst (_≤ limit) (sym (G.folds 0 m)) (Sum.budget (rows input))

  upper : Comparison → card (_ , W.base-finite) ≤ 2 ^ Finite.At.rank (2 + k) (suc n) zero-<suc
  upper input = ≤-trans {k = card (_ , W.base-finite)} {m = W.page-product} {n = limit}
    W.upper (page-bound input)
