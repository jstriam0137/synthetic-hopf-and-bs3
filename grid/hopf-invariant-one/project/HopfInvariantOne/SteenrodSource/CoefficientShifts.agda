{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientShifts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientMonomial

abstract
  shift-one-scale-left : (n : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n)
    → shift-one n e v ≡ scale-left 1 n e v
  shift-one-scale-left n e v = decode-injective (suc n) _ _ λ t →
    decode-shift-one n e v t ∙ sym (decode-scale-left 1 n e v t)

  coefficient-shift-zero : (n : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n)
    → coefficient (suc n) (shift-one n e v) 0 ≡ 0ₖ 0
  coefficient-shift-zero n e v = cong (λ z → coefficient (suc n) z 0) (shift-one-scale-left n e v)
    ∙ coefficient-scale-left-below 1 n e v 0 (0 , refl)

  coefficient-shift-suc : (n : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (suc n) (shift-one n e v) (suc k)
      ≡ mul 1 k e (coefficient n v k)
  coefficient-shift-suc n e v k = cong (λ z → coefficient (suc n) z (suc k)) (shift-one-scale-left n e v)
    ∙ coefficient-scale-left 1 n e v k

raise-by : (r n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (r + n)
raise-by zero n v = v
raise-by (suc r) n v = raise-total (r + n) (raise-by r n v)

linear-power : (r n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (r + n)
linear-power zero n t a = a
linear-power (suc r) n t a = mul 1 (r + n) t (linear-power r n t a)

abstract
  coefficient-raise-by : (r n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (r + n) (raise-by r n v) k ≡ coefficient n v k
  coefficient-raise-by zero n v k = refl
  coefficient-raise-by (suc r) n v k = coefficient-raise (r + n) (raise-by r n v) k
    ∙ coefficient-raise-by r n v k

  decode-raise-by : (r n : ℕ) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (r + n) (raise-by r n v) t ≡ linear-power r n t (decode n v t)
  decode-raise-by zero n v t = refl
  decode-raise-by (suc r) n v t = decode-raise-total (r + n) (raise-by r n v) t
    ∙ cong (mul 1 (r + n) t) (decode-raise-by r n v t)
