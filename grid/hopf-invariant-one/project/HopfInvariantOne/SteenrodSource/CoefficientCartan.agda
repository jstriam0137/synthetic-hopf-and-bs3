{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial

open PlusBis

abstract
  -- A full two-input coefficient-vector product law. The product-vector
  -- operation is independent finite algebraic recursion (Horner product),
  -- not an operation transported across the projective isomorphism.
  coefficient-Cartan-recursive : (n m : ℕ) (a : EM ℤ/2 n) (b : EM ℤ/2 m)
    → coefficients (n + m) (mul n m a b)
      ≡ subst (EM ℤ/2 ˣ_) (cartan-degree-plus n m)
          (product-vector (double n) (double m) (coefficients n a) (coefficients m b))
  coefficient-Cartan-recursive n m a b = sym (decode-injective (double (n + m))
    (subst (EM ℤ/2 ˣ_) (cartan-degree-plus n m)
      (product-vector (double n) (double m) (coefficients n a) (coefficients m b)))
    (coefficients (n + m) (mul n m a b))
    (λ t → decode-degree (cartan-degree-plus n m)
        (product-vector (double n) (double m) (coefficients n a) (coefficients m b)) t
      ∙ cong (subst (EM ℤ/2) (cartan-degree-plus n m))
          (decode-product-vector (double n) (double m) (coefficients n a) (coefficients m b) t
            ∙ cong₂ (mul (double n) (double m)) (coefficients-power n a t) (coefficients-power m b t))
      ∙ sym (power-cartan-plus n m a b t)
      ∙ sym (coefficients-power (n + m) (mul n m a b) t)))

  -- Extract the actual Sq coefficient. Identifying this finite recursive
  -- product with the conventional displayed Cauchy sum is a separate
  -- reindexing lemma; it is not asserted by this theorem's name or type.
  Sq-Cartan-recursive : (n m i : ℕ) (p : i ≤ n + m) (a : EM ℤ/2 n) (b : EM ℤ/2 m)
    → Sq (n + m) i p (mul n m a b)
      ≡ projˣ (EM ℤ/2) (double n + double m) (i +' (n + m))
          (subst ((i +' (n + m)) ≤_) (sym (cartan-degree-plus n m)) (SqIneq (n + m) i p))
          (product-vector (double n) (double m) (coefficients n a) (coefficients m b))
  Sq-Cartan-recursive n m i p a b = coefficients-square (n + m) i p (mul n m a b)
    ∙ cong (projˣ (EM ℤ/2) (double (n + m)) (i +' (n + m)) (SqIneq (n + m) i p))
        (coefficient-Cartan-recursive n m a b)
    ∙ projection-degree (cartan-degree-plus n m) (i +' (n + m))
        (subst ((i +' (n + m)) ≤_) (sym (cartan-degree-plus n m)) (SqIneq (n + m) i p))
        (SqIneq (n + m) i p)
        (product-vector (double n) (double m) (coefficients n a) (coefficients m b))
