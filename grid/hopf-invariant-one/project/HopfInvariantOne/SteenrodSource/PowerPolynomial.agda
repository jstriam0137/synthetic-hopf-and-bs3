{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.PowerPolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerAdditivity
open import HopfInvariantOne.SteenrodSource.OnePowerFormula
open import HopfInvariantOne.SteenrodSource.SquareCoefficients

-- Multiplication of a polynomial in t by t²+ut, using only two shifts
-- and coefficient addition. In particular no power operation appears in
-- this definition of the quadratic substitution step.
quadratic-step : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (2 + n)
quadratic-step n u v = raise-total (suc n)
  (add-vector (suc n) (shift-one n u v) (raise-total n v))

abstract
  associative-linear : (n : ℕ) (t u : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 (suc n) t (mul 1 n u a) ≡ mul 2 n (mul 1 1 t u) a
  associative-linear n t u a =
    sym (transportRefl (mul 1 (suc n) t (mul 1 n u a)))
    ∙ fromPathP (mul-assoc 1 1 n t u a)

  commutative-linear : (t u : EM ℤ/2 1) → mul 1 1 t u ≡ mul 1 1 u t
  commutative-linear t u = sym (degree-loop 2 (+-comm 1 1) (mul 1 1 t u))
    ∙ fromPathP (mul-comm 1 1 t u)

  decode-quadratic-step : (n : ℕ) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (2 + n) (quadratic-step n u v) t
      ≡ mul 2 n (power 1 t u) (decode n v t)
  decode-quadratic-step n u v t =
    decode-raise-total (suc n) (add-vector (suc n) (shift-one n u v) (raise-total n v)) t
    ∙ cong (mul 1 (suc n) t)
        (decode-add-vector (suc n) (shift-one n u v) (raise-total n v) t
          ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc n}) (decode-shift-one n u v t) (decode-raise-total n v t))
    ∙ mul-distrib-left 1 (suc n) t (mul 1 n u (decode n v t)) (mul 1 n t (decode n v t))
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 2 + n})
        (associative-linear n t u (decode n v t)
          ∙ cong (λ z → mul 2 n z (decode n v t)) (commutative-linear t u))
        (associative-linear n t t (decode n v t))
    ∙ sym (mul-distrib-right 2 n (mul 1 1 u t) (mul 1 1 t t) (decode n v t))
    ∙ cong (λ z → mul 2 n z (decode n v t)) (sym (power-one t u))

-- A finite Horner algorithm for applying an actual total power to a
-- polynomial. It is driven by the proved quadratic formula for a
-- degree-one class, additivity and Cartan; the proof is below.
power-vector : (n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 1 → EM ℤ/2 ˣ (double n)
power-vector zero a u = power 0 a u
power-vector (suc n) (v , a) u = add-vector (double (suc n))
  (subst (EM ℤ/2 ˣ_) (cartan-degree-plus 1 n) (quadratic-step (double n) u (power-vector n v u)))
  (constant-vector (double (suc n)) (power (suc n) a u))

abstract
  decode-power-vector : (n : ℕ) (v : EM ℤ/2 ˣ n) (u t : EM ℤ/2 1)
    → decode (double n) (power-vector n v u) t ≡ power n (decode n v t) u
  decode-power-vector zero a u t = decode-zero (power 0 a u) t
    ∙ cong (λ z → power 0 z u) (sym (decode-zero a t))
  decode-power-vector (suc n) (v , a) u t =
    decode-add-vector (double (suc n))
      (subst (EM ℤ/2 ˣ_) (cartan-degree-plus 1 n) (quadratic-step (double n) u (power-vector n v u)))
      (constant-vector (double (suc n)) (power (suc n) a u)) t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = double (suc n)})
        (decode-degree (cartan-degree-plus 1 n) (quadratic-step (double n) u (power-vector n v u)) t
          ∙ cong (subst (EM ℤ/2) (cartan-degree-plus 1 n))
              (decode-quadratic-step (double n) u (power-vector n v u) t
                ∙ cong (mul 2 (double n) (power 1 t u)) (decode-power-vector n v u t))
          ∙ sym (power-cartan-plus 1 n t (decode n v t) u))
        (decode-constant (double (suc n)) (power (suc n) a u) t)
    ∙ sym (power-additive (suc n) (mul 1 n t (decode n v t)) a u)
    ∙ cong (λ z → power (suc n) z u) (sym (decode-step-mul n (v , a) t))

  decode-iterated-coefficients : (n : ℕ) (a : EM ℤ/2 n) (u t : EM ℤ/2 1)
    → decode (double (double n)) (power-vector (double n) (coefficients n a) u) t
      ≡ power (double n) (power n a t) u
  decode-iterated-coefficients n a u t = decode-power-vector (double n) (coefficients n a) u t
    ∙ cong (λ z → power (double n) z u) (coefficients-power n a t)
