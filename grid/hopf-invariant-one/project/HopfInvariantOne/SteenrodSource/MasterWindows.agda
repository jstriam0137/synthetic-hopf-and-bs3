{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.MasterWindows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (case_return_of_)
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.Algebra.BinomialSymmetry using (choose₂-complement)
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerAdditivity
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial
open import HopfInvariantOne.SteenrodSource.SecondCoefficient
open import HopfInvariantOne.SteenrodSource.SecondTermLaws
open import HopfInvariantOne.SteenrodSource.MasterCoefficientSum
open import HopfInvariantOne.SteenrodSource.MasterWindowArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (module Sum; sumBelowₖ)

left-terms : (N a b : ℕ) → EM ℤ/2 N → ℕ → EM ℤ/2 (output-degree N a b)
left-terms N a b x ell = scaleₖ (output-degree N a b) (choose₂ ((N ∸ b) ∸ ell) ell)
  (W N (output-degree N a b) (b + ell) x)

right-terms : (N a b : ℕ) → EM ℤ/2 N → ℕ → EM ℤ/2 (output-degree N a b)
right-terms N a b x j = scaleₖ (output-degree N a b) (choose₂ (N ∸ j) (a ∸ (2 · j)))
  (W N (output-degree N a b) j x)

module Window (N a b : ℕ) (large : 2 · a + b ≤ N) (x : EM ℤ/2 N) where
  L : ℕ
  L = output-degree N a b

  left-node : (j : ℕ) → j ≤ double N → EM ℤ/2 L
  left-node j p = second-term (fst p) j (C N x j) (left-index N b) L

  right-node : (j : ℕ) → j ≤ double N → EM ℤ/2 L
  right-node j p = second-term (fst p) j (C N x j) (right-index N a) L

  abstract
    left-before : (j : ℕ) → j < N + b → (p : j ≤ double N) → left-node j p ≡ 0ₖ L
    left-before j before p = case Dichotomyℕ (double j) (left-index N b) return (λ _ → left-node j p ≡ 0ₖ L) of λ where
      (inl (s , q)) → second-term-binomial-zero (fst p) j s (left-index N b) L q (C N x j)
        (left-before-exponent N b j (fst p) s (snd p) q before)
      (inr high) → second-term-negative (fst p) j (C N x j) (left-index N b) L high

    left-after : (j : ℕ) → (N + b) + a < j → (p : j ≤ double N) → left-node j p ≡ 0ₖ L
    left-after j after p = second-term-below-input (fst p) j (C N x j) (left-index N b) L
      (subst (_< j) rearrange after)
      where
      rearrange : (N + b) + a ≡ L
      rearrange = solveℕ!

    left-value : (ell : ℕ) → ell ≤ a → (p : (N + b) + ell ≤ double N)
      → left-node ((N + b) + ell) p ≡ left-terms N a b x ell
    left-value ell bound p = second-term-positive (fst p) node-degree s (left-index N b) L
        (left-column-equation N b ell s column-equation) (C N x node-degree)
      ∙ cong (λ bit → scaleₖ L bit (C node-degree (C N x node-degree) L))
          (choose₂-complement (fst p) s ell (left-complement N b ell (fst p) s (snd p) column-equation)
            ∙ cong (λ row → choose₂ row ell) (left-row N b ell (fst p) (snd p)))
      ∙ cong (scaleₖ L (choose₂ ((N ∸ b) ∸ ell) ell))
          (cong (λ j → C j (C N x j) L) (sym (+-assoc N b ell)))
      where
      node-degree : ℕ
      node-degree = (N + b) + ell
      column : 2 · ell + b ≤ N
      column = left-column-bound N a b ell large bound
      s : ℕ
      s = fst column
      column-equation : s + (2 · ell + b) ≡ N
      column-equation = snd column

    left-window : coefficient-sum N x (left-index N b) L
      ≡ sumBelowₖ L (suc a) (left-terms N a b x)
    left-window = Sum.interval-values L (double N) (N + b) a left-node (left-terms N a b x)
      (left-window-bound N a b large) left-before left-after left-value

    right-before : (j : ℕ) → j < N → (p : j ≤ double N) → right-node j p ≡ 0ₖ L
    right-before j before p = cong (λ z → second-term (fst p) j z (right-index N a) L)
        (coefficient-negative N j before x)
      ∙ second-term-zero (fst p) j (right-index N a) L

    right-after : (j : ℕ) → N + half a < j → (p : j ≤ double N) → right-node j p ≡ 0ₖ L
    right-after j after p = second-term-negative (fst p) j (C N x j) (right-index N a) L
      (right-after-exponent N a j after)

    right-value : (j : ℕ) → j ≤ half a → (p : N + j ≤ double N)
      → right-node (N + j) p ≡ right-terms N a b x j
    right-value j bound p = second-term-positive (fst p) (N + j) (a ∸ (2 · j)) (right-index N a) L
        (right-column-equation N a j (a ∸ (2 · j)) (≤-∸-+-cancel (half-column a j bound))) (C N x (N + j))
      ∙ cong (λ row → scaleₖ L (choose₂ row (a ∸ (2 · j))) (W N L j x)) (right-row N j (fst p) (snd p))

    right-window : coefficient-sum N x (right-index N a) L
      ≡ sumBelowₖ L (suc (half a)) (right-terms N a b x)
    right-window = Sum.interval-values L (double N) N (half a) right-node (right-terms N a b x)
      (right-window-bound N a b large) right-before right-after right-value

    -- The conventional two finite master sums, derived for the actual
    -- coefficient words. All discarded nodes have proved vanishing.
    coefficient-master : sumBelowₖ L (suc a) (left-terms N a b x)
      ≡ sumBelowₖ L (suc (half a)) (right-terms N a b x)
    coefficient-master = sym left-window
      ∙ sym (cong (λ k → coefficient-sum N x k L) Coords.left-coordinate)
      ∙ master-coefficient-sum N x Coords.t-exponent Coords.u-exponent L Coords.total-coordinate
      ∙ cong (λ k → coefficient-sum N x k L) Coords.right-coordinate
      ∙ right-window
      where
      module Coords = Coordinates N a b large
