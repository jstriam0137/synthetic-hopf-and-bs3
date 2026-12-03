{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.LinearCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientProjection
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.OnePowerFormula

open PlusBis

linear-vector : (n : ℕ) (e : EM ℤ/2 1) (a : EM ℤ/2 n) → EM ℤ/2 ˣ (2 + double n)
linear-vector n e a = raise-total (suc (double n)) (shift-one (double n) e (coefficients n a))

abstract
  linear-vector-evaluation : (n : ℕ) (e : EM ℤ/2 1) (a : EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode (2 + double n) (linear-vector n e a) t
      ≡ mul 2 (double n) (mul 1 1 t e) (power n a t)
  linear-vector-evaluation n e a t =
    decode-raise-total (suc (double n)) (shift-one (double n) e (coefficients n a)) t
    ∙ cong (mul 1 (suc (double n)) t)
        (decode-shift-one (double n) e (coefficients n a) t
          ∙ cong (mul 1 (double n) e) (coefficients-power n a t))
    ∙ mul-assoc 1 1 (double n) t e (power n a t)

  coefficients-linear : (n : ℕ) (e : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 1 e e ≡ 0ₖ 2
    → coefficients (suc n) (mul 1 n e a)
      ≡ subst (EM ℤ/2 ˣ_) (cartan-degree-plus 1 n) (linear-vector n e a)
  coefficients-linear n e a square-zero = sym (decode-injective (double (suc n))
    (subst (EM ℤ/2 ˣ_) (cartan-degree-plus 1 n) (linear-vector n e a))
    (coefficients (suc n) (mul 1 n e a))
    (λ t → decode-degree (cartan-degree-plus 1 n) (linear-vector n e a) t
      ∙ cong (subst (EM ℤ/2) (cartan-degree-plus 1 n))
          (linear-vector-evaluation n e a t
            ∙ cong (λ z → mul 2 (double n) z (power n a t))
                (sym (power-one-square-zero e square-zero t)))
      ∙ sym (power-cartan-plus 1 n e a t)
      ∙ sym (coefficients-power (suc n) (mul 1 n e a) t)))

  -- A genuine coefficient Cartan specialization for the original Sq:
  -- multiplication by a square-zero degree-one class commutes with Sq^0.
  -- No Cartan or normalization law is assumed; the only extra input is
  -- the displayed cup-square nullhomotopy of the degree-one element.
  Sq-zero-linear : (n : ℕ) (p : 0 ≤ suc n) (q : 0 ≤ n)
    (e : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 1 e e ≡ 0ₖ 2
    → Sq (suc n) 0 p (mul 1 n e a) ≡ mul 1 n e (Sq n 0 q a)
  Sq-zero-linear n p q e a square-zero =
    coefficients-square (suc n) 0 p (mul 1 n e a)
    ∙ cong (projˣ (EM ℤ/2) (double (suc n)) (suc n) (SqIneq (suc n) 0 p))
        (coefficients-linear n e a square-zero)
    ∙ projection-degree (cartan-degree-plus 1 n) (suc n)
        (≤-trans (suc-≤-suc (SqIneq n 0 q)) (1 , refl)) (SqIneq (suc n) 0 p)
        (linear-vector n e a)
    ∙ projection-raise-total (suc (double n)) (suc n) (suc-≤-suc (SqIneq n 0 q))
        (shift-one (double n) e (coefficients n a))
    ∙ projection-shift-one (double n) n (SqIneq n 0 q) e (coefficients n a)
    ∙ cong (mul 1 n e) (sym (coefficients-square n 0 q a))
