{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarCofaceSquare as CoBar
import HopfInvariantOne.Algebra.ColoredCobarCofaceRestriction as Restrict
import HopfInvariantOne.Algebra.ColoredCobarBigradedComparison as Bigraded

-- Normalization on every finite colored join and every bidegree.
-- The locally finite table is the coefficient of the reduced
-- coproduct. Its two laws are weight preservation and coassociativity.
module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b))
  (V : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module Bar = CoBar.At A ℕ combine V twice

  module Coalgebra (coassociative : Bar.E.PositiveAssociative) (colors : ℕ) where
    module Q = Restrict.At A combine V twice colors
    module Law = Bar.Law coassociative
    module C = Bigraded.At A weight combine preserves V twice colors
    coface-square : Q.CofaceSquare
    coface-square f as x = Law.square f (Q.S.G.raw 0 as x .fst) (Q.S.G.raw 0 as x .snd)
    module Calculated = C.FromSquare (Q.finite-square coface-square)
    open Calculated public using (surjective; reflects)
