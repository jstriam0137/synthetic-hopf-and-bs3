{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPageCardinals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.FinSet.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Params

module At (B : Type₀) (b₀ : B) (m n : ℕ) where
  d = suc n
  module From (parameters : ∀ s t → s + t ≤ suc d → (u : Params.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
    (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
    row : ℕ → FinSet ℓ-zero
    row = Join.At.With.page-row B b₀ m n ℤ/2 parameters detect
    size : ℕ → ℕ
    size j = card (row j)
    bound : ℕ → ℕ → ℕ
    bound = Join.At.With.row-product B b₀ m n ℤ/2 parameters detect
