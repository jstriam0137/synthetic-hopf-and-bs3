{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPageRowDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinSubsetHomology as Native

module At (B : Type₀) (b₀ : B) (m q t : ℕ) where
  native = Native.At.Source.C.Homology B b₀ m q t .fst
  source : ℕ → Type₀
  source n = Join.At.F.H₁ B b₀ m n ℤ/2 (suc q) .fst

  read-row : (n : ℕ) → q + t ≡ n → (f : isFinSet (source n)) (limit : ℕ)
    → ((w : isFinSet native) → card (native , w) ≤ limit) → card (source n , f) ≤ limit
  read-row n p = J (λ x _ → (f : isFinSet (source x)) (limit : ℕ) →
    ((w : isFinSet native) → card (native , w) ≤ limit) → card (source x , f) ≤ limit)
    (λ f _ input → input f) p
