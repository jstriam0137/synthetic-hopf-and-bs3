{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.WordIdentityDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.CoefficientWordStability
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial using (scaleₖ; mul-scaleₖ)
import HopfInvariantOne.SteenrodSource.FiniteIntervalSum as Interval
open import HopfInvariantOne.Geometry.CircleCupEquivalence

module Sum (n : ℕ) = Interval.Generic (EM ℤ/2 n) (0ₖ n)
  (_+ₖ_ {G = ℤ/2} {n = n}) (rUnitₖ n) (lUnitₖ n) (assocₖ n) (commₖ n)

sumBelowₖ : (n count : ℕ) → (ℕ → EM ℤ/2 n) → EM ℤ/2 n
sumBelowₖ n = Sum.sumBelow n

word-sum : (N L count : ℕ) → (ℕ → Bool) → (ℕ → ℕ) → EM ℤ/2 N → EM ℤ/2 L
word-sum N L count weights indices x = sumBelowₖ L count
  (λ j → scaleₖ L (weights j) (W N L (indices j) x))

abstract
  mul-sum : (L : ℕ) (e : EM ℤ/2 1) (count : ℕ) (f : ℕ → EM ℤ/2 L)
    → mul 1 L e (sumBelowₖ L count f)
      ≡ sumBelowₖ (suc L) count (λ j → mul 1 L e (f j))
  mul-sum L e zero f = mul-zero-right 1 L e
  mul-sum L e (suc count) f = mul-distrib-left 1 L e (f count) (sumBelowₖ L count f)
    ∙ cong (mul 1 L e (f count) +ₖ_) (mul-sum L e count f)

  word-sum-linear : (N L count : ℕ) (weights : ℕ → Bool) (indices : ℕ → ℕ)
    (e : EM ℤ/2 1) (x : EM ℤ/2 N) → mul 1 1 e e ≡ 0ₖ 2
    → word-sum (suc N) (suc L) count weights indices (mul 1 N e x)
      ≡ mul 1 L e (word-sum N L count weights indices x)
  word-sum-linear N L count weights indices e x square-zero =
    Sum.sum-cong (suc L) count
      (λ j → scaleₖ (suc L) (weights j) (W (suc N) (suc L) (indices j) (mul 1 N e x)))
      (λ j → mul 1 L e (scaleₖ L (weights j) (W N L (indices j) x)))
      (λ j _ → cong (scaleₖ (suc L) (weights j)) (W-linear N L (indices j) e x square-zero)
        ∙ sym (mul-scaleₖ L e (weights j) (W N L (indices j) x)))
    ∙ sym (mul-sum L e count (λ j → scaleₖ L (weights j) (W N L (indices j) x)))

-- Descend an actual finite word identity using cup with the circle
-- generator. The inverse of the actual cup-circle equivalence detects
-- equality. No stability axiom or classifying-space realization is used.
module Identity (b count : ℕ) (weights : ℕ → Bool) (indices : ℕ → ℕ) where

  Law : (N L : ℕ) → Type₀
  Law N L = (x : EM ℤ/2 N) → W N L b x ≡ word-sum N L count weights indices x

  abstract
    descend : (N L : ℕ) → Law (suc N) (suc L) → Law N L
    descend N L higher x =
      sym (retEq (cup-circle-equivalence L) (W N L b x))
      ∙ cong (invEq (cup-circle-equivalence L)) circle-path
      ∙ retEq (cup-circle-equivalence L) (word-sum N L count weights indices x)
      where
      circle-path : cup-circle L (W N L b x) ≡ cup-circle L (word-sum N L count weights indices x)
      circle-path = →∙Homogeneous≡ (isHomogeneousEM (suc L)) (funExt λ s →
        sym (W-linear N L b (circle-generator .fst s) x (circle-generator-square-zero s))
        ∙ higher (mul 1 N (circle-generator .fst s) x)
        ∙ word-sum-linear N L count weights indices (circle-generator .fst s) x
            (circle-generator-square-zero s))

    descend-offset : (shift N L : ℕ) → Law (shift + N) (shift + L) → Law N L
    descend-offset zero N L higher = higher
    descend-offset (suc shift) N L higher =
      descend-offset shift N L (descend (shift + N) (shift + L) higher)

    lower-to : (N M extra : ℕ) → N ≤ M → Law M (M + extra) → Law N (N + extra)
    lower-to N M extra bound higher = descend-offset (bound .fst) N (N + extra)
      (subst (Law (bound .fst + N)) (sym (+-assoc (bound .fst) N extra))
        (subst (λ d → Law d (d + extra)) (sym (bound .snd)) higher))
