{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientMonomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences

last-scale-right : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n)
  → lastˣ (EM ℤ/2) (n + c) (scale-right c n b v)
    ≡ mul n c (lastˣ (EM ℤ/2) n v) b
last-scale-right c zero b a = last-constant c (mul 0 c a b)
last-scale-right c (suc n) b v = refl

private
  scale-right-distance : (c d k : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ (d + k))
    → projˣ (EM ℤ/2) ((d + k) + c) (k + c) (d , +-assoc d k c) (scale-right c (d + k) b v)
      ≡ mul k c (projˣ (EM ℤ/2) (d + k) k (d , refl) v) b
  scale-right-distance c zero k b v =
    transportRefl (lastˣ (EM ℤ/2) (k + c) (scale-right c k b v))
    ∙ last-scale-right c k b v
    ∙ cong (λ z → mul k c z b) (sym (transportRefl (lastˣ (EM ℤ/2) k v)))
  scale-right-distance c (suc d) k b (v , a) =
    cong (λ p → projˣ (EM ℤ/2) ((d + k) + c) (k + c) p (scale-right c (d + k) b v))
      (isProp≤ _ (d , +-assoc d k c))
    ∙ scale-right-distance c d k b v

abstract
  projection-scale-right : (c n k : ℕ) (p : k ≤ n) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n)
    → projˣ (EM ℤ/2) (n + c) (k + c) (≤-+ʳ p) (scale-right c n b v)
      ≡ mul k c (projˣ (EM ℤ/2) n k p v) b
  projection-scale-right c n k (d , q) b v =
    J (λ n q → (v : EM ℤ/2 ˣ n)
        → projˣ (EM ℤ/2) (n + c) (k + c) (≤-+ʳ (d , q)) (scale-right c n b v)
          ≡ mul k c (projˣ (EM ℤ/2) n k (d , q) v) b)
      (λ v → cong (λ p → projˣ (EM ℤ/2) ((d + k) + c) (k + c) p (scale-right c (d + k) b v))
          (isProp≤ _ (d , +-assoc d k c))
        ∙ scale-right-distance c d k b v) q v

  coefficient-scale-right-below : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → k < c → coefficient (n + c) (scale-right c n b v) k ≡ 0ₖ k
  coefficient-scale-right-below c zero b a k p = coefficient-constant-below c (mul 0 c a b) k p
  coefficient-scale-right-below c (suc n) b (v , a) k p =
    coefficient-below (suc (n + c)) (scale-right c (suc n) b (v , a)) k (≤-trans bound (1 , refl))
    ∙ projection-low (n + c) k bound (scale-right c n b v) (mul (suc n) c a b)
    ∙ sym (coefficient-below (n + c) (scale-right c n b v) k bound)
    ∙ coefficient-scale-right-below c n b v k p
    where
    bound : k ≤ n + c
    bound = ≤-trans (<-weaken p) ≤SumRight

  coefficient-scale-left-below : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → k < c → coefficient (c + n) (scale-left c n b v) k ≡ 0ₖ k
  coefficient-scale-left-below c n b v k p = coefficient-degree (+-comm n c) (scale-right c n b v) k
    ∙ coefficient-scale-right-below c n b v k p

  coefficient-scale-left : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (c + n) (scale-left c n b v) (c + k) ≡ mul c k b (coefficient n v k)
  coefficient-scale-left c n b v k with Dichotomyℕ k n
  ... | inl p = coefficient-degree (+-comm n c) (scale-right c n b v) (c + k)
    ∙ coefficient-index (n + c) (scale-right c n b v) (+-comm k c)
    ∙ cong (subst (EM ℤ/2) (+-comm k c))
        (coefficient-below (n + c) (scale-right c n b v) (k + c) (≤-+ʳ p)
          ∙ projection-scale-right c n k p b v
          ∙ cong (λ z → mul k c z b) (sym (coefficient-below n v k p)))
    ∙ fromPathP (mul-comm k c (coefficient n v k) b)
  ... | inr p = coefficient-above (c + n) (scale-left c n b v) (c + k)
      (subst (_≤ c + k) (+-suc c n) (≤-+ˡ p))
    ∙ sym (cong (mul c k b) (coefficient-above n v k p) ∙ mul-zero-right c k b)
