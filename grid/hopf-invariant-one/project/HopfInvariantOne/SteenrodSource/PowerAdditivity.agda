{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.PowerAdditivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (transport-addition)
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.Additivity
open import HopfInvariantOne.SteenrodSource.NegativeCoefficients

open PlusBis

abstract
  coefficient-square : (n i : ℕ) (p : i ≤ n) (a : EM ℤ/2 n)
    → coefficient (double n) (coefficients n a) (i +' n) ≡ Sq n i p a
  coefficient-square n i p a =
    coefficient-below (double n) (coefficients n a) (i +' n) (SqIneq n i p)
    ∙ sym (coefficients-square n i p a)

  coefficient-negative : (n k : ℕ) (p : k < n) (a : EM ℤ/2 n)
    → coefficient (double n) (coefficients n a) k ≡ 0ₖ k
  coefficient-negative n k p a with Dichotomyℕ k (double n)
  ... | inl bound = coefficient-below (double n) (coefficients n a) k bound
    ∙ coefficients-below-input n k p bound a
  ... | inr high = coefficient-above (double n) (coefficients n a) k high

  coefficient-square-additive : (n i : ℕ) (p : i ≤ n) (a b : EM ℤ/2 n)
    → coefficient (double n) (coefficients n (a +ₖ b)) (i +' n)
      ≡ coefficient (double n) (coefficients n a) (i +' n)
        +ₖ coefficient (double n) (coefficients n b) (i +' n)
  coefficient-square-additive n i p a b =
    coefficient-square n i p (a +ₖ b) ∙ Sq-additive n i p a b
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = i +' n})
        (sym (coefficient-square n i p a)) (sym (coefficient-square n i p b))

  coefficient-additive-positive : (n i k : ℕ) (p : i ≤ n) (q : i +' n ≡ k)
    (a b : EM ℤ/2 n)
    → coefficient (double n) (coefficients n (a +ₖ b)) k
      ≡ coefficient (double n) (coefficients n a) k
        +ₖ coefficient (double n) (coefficients n b) k
  coefficient-additive-positive n i k p q a b =
    coefficient-index (double n) (coefficients n (a +ₖ b)) q
    ∙ cong (subst (EM ℤ/2) q) (coefficient-square-additive n i p a b)
    ∙ transport-addition q _ _
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (sym (coefficient-index (double n) (coefficients n a) q))
        (sym (coefficient-index (double n) (coefficients n b) q))

  coefficient-additive : (n : ℕ) (a b : EM ℤ/2 n) (k : ℕ)
    → coefficient (double n) (coefficients n (a +ₖ b)) k
      ≡ coefficient (double n) (coefficients n a) k
        +ₖ coefficient (double n) (coefficients n b) k
  coefficient-additive n a b k with Dichotomyℕ k (double n)
  ... | inr high = coefficient-above (double n) (coefficients n (a +ₖ b)) k high
    ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (coefficient-above (double n) (coefficients n a) k high)
        (coefficient-above (double n) (coefficients n b) k high)
      ∙ rUnitₖ k (0ₖ k))
  ... | inl bound with Dichotomyℕ n k
  ...   | inr low = coefficient-negative n k low (a +ₖ b)
    ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (coefficient-negative n k low a) (coefficient-negative n k low b)
      ∙ rUnitₖ k (0ₖ k))
  ...   | inl (i , q) = coefficient-additive-positive n i k
      (≤-+-cancelʳ (subst (_≤ (n + n)) (sym q)
        (subst (k ≤_) (+'≡+ n n) bound)))
      (+'≡+ i n ∙ q) a b

  coefficients-additive : (n : ℕ) (a b : EM ℤ/2 n)
    → coefficients n (a +ₖ b)
      ≡ add-vector (double n) (coefficients n a) (coefficients n b)
  coefficients-additive n a b = coefficient-ext (double n) _ _ λ k →
    coefficient-additive n a b k
    ∙ sym (coefficient-add (double n) (coefficients n a) (coefficients n b) k)

  -- Additivity of the actual total power, with all negative coefficients
  -- and all zero tails accounted for. No polynomial or square law is
  -- assumed in this statement: it follows from the actual checked Sq.
  power-additive : (n : ℕ) (a b : EM ℤ/2 n) (t : EM ℤ/2 1)
    → power n (a +ₖ b) t ≡ power n a t +ₖ power n b t
  power-additive n a b t = sym (coefficients-power n (a +ₖ b) t)
    ∙ cong (λ v → decode (double n) v t) (coefficients-additive n a b)
    ∙ decode-add-vector (double n) (coefficients n a) (coefficients n b) t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = double n}) (coefficients-power n a t) (coefficients-power n b t)
