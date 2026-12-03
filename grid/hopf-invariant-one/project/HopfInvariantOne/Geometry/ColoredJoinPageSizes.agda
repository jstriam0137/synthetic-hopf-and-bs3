{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPageSizes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinPageFold as Data
import HopfInvariantOne.Geometry.ColoredJoinVacantCardinality as Vacant
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Params
import HopfInvariantOne.Algebra.FiniteDiagonalCardinality as Numbers

-- The cardinality product uses the actual geometric rows. In positive
-- total degree the vertex row and all rows beyond that degree have size one.
module At (B : Type₀) (b₀ : B) (m n : ℕ) where
  d = suc n
  module From (parameters : ∀ s t → s + t ≤ suc d → (u : Params.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
    (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
    private module D = Data.At.From B b₀ m n parameters detect using (row; size; bound; folds)
    open D using (row; size; bound; folds) public
    vacant : ∀ j → d < j → size j ≡ 1
    vacant j negative = Vacant.At.vacant B b₀ m n j negative (row j .snd)
    vertex : size 0 ≡ 1
    vertex = Vacant.At.vertex B b₀ m n (row 0 .snd)

