{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientWordStability where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientShifts
open import HopfInvariantOne.SteenrodSource.LinearCartan

-- Stability in coefficient-degree notation, including every lower and
-- upper zero tail. There is no bound on k or on the word index b.
abstract
  C-linear : (n : ℕ) (e : EM ℤ/2 1) (x : EM ℤ/2 n)
    → mul 1 1 e e ≡ 0ₖ 2 → (k : ℕ)
    → C (suc n) (mul 1 n e x) (suc k) ≡ mul 1 k e (C n x k)
  C-linear n e x square-zero k =
    cong (λ v → coefficient (double (suc n)) v (suc k))
      (coefficients-linear n e x square-zero)
    ∙ coefficient-degree (cartan-degree-plus 1 n) (linear-vector n e x) (suc k)
    ∙ coefficient-raise (suc (double n)) (shift-one (double n) e (coefficients n x)) (suc k)
    ∙ coefficient-shift-suc (double n) e (coefficients n x) k

  W-linear : (N L b : ℕ) (e : EM ℤ/2 1) (x : EM ℤ/2 N)
    → mul 1 1 e e ≡ 0ₖ 2
    → W (suc N) (suc L) b (mul 1 N e x) ≡ mul 1 L e (W N L b x)
  W-linear N L b e x square-zero =
    cong (λ y → C (suc (N + b)) y (suc L)) (C-linear N e x square-zero (N + b))
    ∙ C-linear (N + b) e (C N x (N + b)) square-zero L
