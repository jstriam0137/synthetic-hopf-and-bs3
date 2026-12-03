{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinVacantCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.FinSet.Base using (card; isFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.ColoredJoinRankBound as J
import HopfInvariantOne.Geometry.ColoredJoinVacantColumns as V

module At (B : Type₀) (b₀ : B) (m n : ℕ) where
  H : ℕ → Type₀
  H j = J.At.F.H₁ B b₀ m n ℤ/2 j .fst
  abstract
    vacant : ∀ j → suc n < j → (f : isFinSet (H j)) → card (H j , f) ≡ 1
    vacant j p f = isContr→card≡1 (H j , f) (V.At.above B b₀ m n ℤ/2 j p)
    vertex : (f : isFinSet (H 0)) → card (H 0 , f) ≡ 1
    vertex f = isContr→card≡1 (H 0 , f) (V.At.first B b₀ m n ℤ/2)
