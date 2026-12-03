{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleJoinInteriorProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _^_; injSuc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-<suc; ≤-reflexive; ≤<-trans; suc-≤-suc; ≤SumLeft)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
import HopfInvariantOne.Geometry.AdmissibleJoinPageProduct as Sum
import HopfInvariantOne.Geometry.ColoredJoinPageRowDegree as Row
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite

module At (B : Type₀) (b₀ : B) (m k D n : ℕ) (inside : suc n ≤ suc D) (colors : suc (suc n) < m)
  (parameters : ∀ s t → s + t ≤ suc (suc n) → (u : P.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
  (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
  private module A = Sum.At B b₀ m k D n inside using (normalized-size)
  private module G = Sum.At.From B b₀ m k D n inside parameters detect using (PerRow; upper; module W)
  module R (q t : ℕ) = Row.At B b₀ m q t using (native; read-row)

  Comparison : Type₀
  Comparison = (q t : ℕ) → suc (suc q) < m → q + t ≡ n →
    (w : isFinSet (R.native q t)) → card (R.native q t , w) ≡ A.normalized-size q t

  rows : Comparison → G.PerRow
  rows input q t present sum = R.read-row q t n (injSuc sum) (G.W.page-row (suc q) .snd)
    (A.normalized-size q t) λ w → ≤-reflexive (input q t room (injSuc sum) w)
    where
    room : suc (suc q) < m
    room = ≤<-trans (suc-≤-suc (subst (suc q ≤_) sum (≤SumLeft {n = suc q} {k = t}))) colors

  upper : Comparison → card (_ , G.W.base-finite) ≤ 2 ^ Finite.At.rank (2 + k) (suc n) zero-<suc
  upper input = G.upper (rows input)
