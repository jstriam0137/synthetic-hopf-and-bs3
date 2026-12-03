{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.LinearCartanAll where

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
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientProjection
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.LinearCartan

open PlusBis

abstract
  projection-index : (N : ℕ) {i j : ℕ} (p : i ≡ j)
    (q : i ≤ N) (r : j ≤ N) (v : EM ℤ/2 ˣ N)
    → projˣ (EM ℤ/2) N j r v ≡ subst (EM ℤ/2) p (projˣ (EM ℤ/2) N i q v)
  projection-index N {i} = J
    (λ j p → (q : i ≤ N) (r : j ≤ N) (v : EM ℤ/2 ˣ N)
      → projˣ (EM ℤ/2) N j r v ≡ subst (EM ℤ/2) p (projˣ (EM ℤ/2) N i q v))
    (λ q r v → cong (λ s → projˣ (EM ℤ/2) N i s v) (isProp≤ r q)
      ∙ sym (transportRefl (projˣ (EM ℤ/2) N i q v)))

  coefficients-linear-projection : (n : ℕ) (e : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 1 e e ≡ 0ₖ 2
    → (k : ℕ) (p : k ≤ double n) (q : suc k ≤ double (suc n))
    → projˣ (EM ℤ/2) (double (suc n)) (suc k) q (coefficients (suc n) (mul 1 n e a))
      ≡ mul 1 k e (projˣ (EM ℤ/2) (double n) k p (coefficients n a))
  coefficients-linear-projection n e a square-zero k p q =
    cong (projˣ (EM ℤ/2) (double (suc n)) (suc k) q) (coefficients-linear n e a square-zero)
    ∙ projection-degree (cartan-degree-plus 1 n) (suc k)
        (≤-trans (suc-≤-suc p) (1 , refl)) q (linear-vector n e a)
    ∙ projection-raise-total (suc (double n)) (suc k) (suc-≤-suc p)
        (shift-one (double n) e (coefficients n a))
    ∙ projection-shift-one (double n) k p e (coefficients n a)

linear-output-degree : (n i : ℕ) → suc (i +' n) ≡ i +' suc n
linear-output-degree n i = cong suc (+'≡+ i n)
  ∙ sym (+-suc i n) ∙ sym (+'≡+ i (suc n))

abstract
  -- All permitted square indices commute with cup by a square-zero
  -- degree-one element, with every output-degree transport displayed.
  Sq-linear : (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
    (e : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 1 e e ≡ 0ₖ 2
    → Sq (suc n) i q (mul 1 n e a)
      ≡ subst (EM ℤ/2) (linear-output-degree n i) (mul 1 (i +' n) e (Sq n i p a))
  Sq-linear n i p q e a square-zero =
    coefficients-square (suc n) i q (mul 1 n e a)
    ∙ projection-index (double (suc n)) (linear-output-degree n i)
        (subst (_≤ double (suc n)) (sym (linear-output-degree n i)) (SqIneq (suc n) i q))
        (SqIneq (suc n) i q) (coefficients (suc n) (mul 1 n e a))
    ∙ cong (subst (EM ℤ/2) (linear-output-degree n i))
        (coefficients-linear-projection n e a square-zero (i +' n) (SqIneq n i p)
          (subst (_≤ double (suc n)) (sym (linear-output-degree n i)) (SqIneq (suc n) i q))
          ∙ cong (mul 1 (i +' n) e) (sym (coefficients-square n i p a)))
