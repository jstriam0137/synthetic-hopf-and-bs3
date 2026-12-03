{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPageFold where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.FinSet.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinPageCardinals as Data
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Params
import HopfInvariantOne.Algebra.FiniteDiagonalCardinality as Numbers

private
  fold : (s : ℕ → ℕ) (b : ℕ → ℕ → ℕ) → (∀ j → b j 0 ≡ 1)
    → (∀ j l → b j (suc l) ≡ b (suc j) l · s j) → ∀ j l → b j l ≡ Numbers.product s j l
  fold s b z step j zero = z j
  fold s b z step j (suc l) = step j l ∙ cong (_· s j) (fold s b z step (suc j) l)

-- The cardinality product uses the actual geometric rows. In positive
-- total degree the vertex row and all rows beyond that degree have size one.
module At (B : Type₀) (b₀ : B) (m n : ℕ) where
  d = suc n
  module From (parameters : ∀ s t → s + t ≤ suc d → (u : Params.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
    (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
    private module D = Data.At.From B b₀ m n parameters detect using (row; size; bound)
    open D using (row; size; bound) public
    folds : ∀ j l → bound j l ≡ Numbers.product size j l
    folds = fold size bound (λ j → refl) (λ j l → refl)
