{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenOddSupport where

-- In stem 19 the first-occurrence theorem supplies the factor at
-- eleven and excludes every larger prime. Only five and seven
-- require independent vanishing calculations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (≤SumLeft; suc-≤-suc; zero-≤; _<_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import OddPrimeAlternatives
open import Cubical.Algebra.Group.Base using (Group₀)
open import PrimaryVanishing using (Free)
open import FirstPrimeCharts using (Prime)
import FirstPrimeCharts

Range : (i : ℕ) → 18 < 2 + (9 + i) · 2
Range i = ≤SumLeft {n = 19} {k = 1 + i · 2}

module High (i : ℕ) (h : Prime (12 + i)) = FirstPrimeCharts.At.Below (9 + i) h 18 (Range i)

module At (G : Group₀) (five : Free 5 G) (seven : Free 7 G)
  (above : (i : ℕ) → Prime (12 + i) → Free (12 + i) G) where

  open OddPrimeAlternatives.At G 11 (inr five) (inr seven) (inl refl) above public using (outside)
