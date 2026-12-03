{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CartanSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (sum; sum≤)
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.PowerAdditivity using (coefficient-negative)
open import HopfInvariantOne.SteenrodSource.CartanCauchy
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (module Sum; sumBelowₖ)

private
  shuffle-degree : (n m d j : ℕ) → (n + d) + (m + j) ≡ (n + m) + (d + j)
  shuffle-degree n m d j = solveℕ!

cartan-summand-degree : (n m i j : ℕ) → j ≤ i
  → (n + (i ∸ j)) + (m + j) ≡ (n + m) + i
cartan-summand-degree n m i j p = shuffle-degree n m (i ∸ j) j
  ∙ cong ((n + m) +_) (≤-∸-+-cancel p)

cartan-summand : (n m i : ℕ) → EM ℤ/2 n → EM ℤ/2 m
  → (j : ℕ) → j ≤ i → EM ℤ/2 ((n + m) + i)
cartan-summand n m i x y j p = subst (EM ℤ/2) (cartan-summand-degree n m i j p)
  (mul (n + (i ∸ j)) (m + j) (Sq⁺ n (i ∸ j) x) (Sq⁺ m j y))

-- Extending the summand beyond j=i is only a total-function convenience
-- for the displayed descending finite sum. Those entries are never used.
cartan-term : (n m i : ℕ) → EM ℤ/2 n → EM ℤ/2 m → ℕ → EM ℤ/2 ((n + m) + i)
cartan-term n m i x y = Sum.extend ((n + m) + i) i (cartan-summand n m i x y)

abstract
  cartan-term-below : (n m i : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m) (j : ℕ) (p : j ≤ i)
    → cartan-term n m i x y j ≡ cartan-summand n m i x y j p
  cartan-term-below n m i x y j p = Sum.extend-below ((n + m) + i) i (cartan-summand n m i x y) j p

module Calculation (n m i : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m) where
  L : ℕ
  L = (n + m) + i

  source-term : (j : ℕ) → j ≤ L → EM ℤ/2 L
  source-term j p = subst (EM ℤ/2) (snd p) (mul (fst p) j (C n x (fst p)) (C m y j))

  abstract
    before : (j : ℕ) → j < m → (p : j ≤ L) → source-term j p ≡ 0ₖ L
    before j low p = cong (subst (EM ℤ/2) (snd p))
        (cong (mul (fst p) j (C n x (fst p))) (coefficient-negative m j low y)
          ∙ mul-zero-right (fst p) j (C n x (fst p)))
      ∙ subst-EM-0ₖ (snd p)

    after : (j : ℕ) → m + i < j → (p : j ≤ L) → source-term j p ≡ 0ₖ L
    after j high p = cong (subst (EM ℤ/2) (snd p))
        (cong (λ z → mul (fst p) j z (C m y j)) (coefficient-negative n (fst p) low x)
          ∙ mul-zero-left (fst p) j (C m y j))
      ∙ subst-EM-0ₖ (snd p)
      where
      low : fst p < n
      low = ≤-+-cancelʳ {k = m + i}
        (subst (fst p + (m + i) <_) (snd p ∙ sym (+-assoc n m i)) (<-+ˡ {k = fst p} high))

    value : (j : ℕ) → j ≤ i → (p : m + j ≤ L)
      → source-term (m + j) p ≡ cartan-term n m i x y j
    value j bound p = cong (source-term (m + j))
        (isProp≤ p (n + (i ∸ j) , cartan-summand-degree n m i j bound))
      ∙ sym (cartan-term-below n m i x y j bound)

    interval-Cartan : sum≤ L source-term (_+ₖ_ {G = ℤ/2} {n = L})
      ≡ sumBelowₖ L (suc i) (cartan-term n m i x y)
    interval-Cartan = Sum.interval-values L L m i source-term (cartan-term n m i x y)
      (n , +-assoc n m i) before after value

-- The conventional i+1-term Cartan formula for the actual squares,
-- extended by the proved unstable zero tails. The term in position j is
-- Sq^(i-j)(x) cup Sq^j(y), in the explicitly identified total degree.
abstract
  Sq⁺-Cartan : (n m i : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m)
    → Sq⁺ (n + m) i (mul n m x y)
      ≡ sumBelowₖ ((n + m) + i) (suc i) (cartan-term n m i x y)
  Sq⁺-Cartan n m i x y = coefficient-Cartan-Cauchy n m x y ((n + m) + i)
    ∙ Calculation.interval-Cartan n m i x y
