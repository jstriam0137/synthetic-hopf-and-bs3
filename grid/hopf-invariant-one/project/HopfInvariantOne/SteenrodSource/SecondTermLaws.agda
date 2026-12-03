{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.SecondTermLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Bool.Base
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-suc-suc)
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerAdditivity
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial
open import HopfInvariantOne.SteenrodSource.SecondCoefficient

abstract
  choose₂-above-zero : (n k : ℕ) → n < k → choose₂ n k ≡ false
  choose₂-above-zero n zero p = Empty.rec (¬-<-zero p)
  choose₂-above-zero zero (suc k) p = refl
  choose₂-above-zero (suc n) (suc k) p = choose₂-suc-suc n k
    ∙ cong₂ _⊕_ (choose₂-above-zero n (suc k) (≤-trans (pred-≤-pred p) (1 , refl)))
        (choose₂-above-zero n k (pred-≤-pred p))

  scaleₖ-zero : (n : ℕ) (b : Bool) → scaleₖ n b (0ₖ n) ≡ 0ₖ n
  scaleₖ-zero n false = refl
  scaleₖ-zero n true = refl

  second-term-positive : (r n s k l : ℕ) (q : s + double n ≡ k) (a : EM ℤ/2 n)
    → second-term r n a k l ≡ scaleₖ l (choose₂ r s) (coefficient (double n) (coefficients n a) l)
  second-term-positive r n s k l q a = sym (extract-quadratic-term r n a k l)
    ∙ extract-quadratic-monomial-index r n s k l q a

  second-term-negative : (r n : ℕ) (a : EM ℤ/2 n) (k l : ℕ) → k < double n
    → second-term r n a k l ≡ 0ₖ l
  second-term-negative r n a k l p = sym (extract-quadratic-term r n a k l)
    ∙ extract-quadratic-monomial-below r n k l a p

  second-term-coefficient-zero : (r n : ℕ) (a : EM ℤ/2 n) (k l : ℕ)
    → coefficient (double n) (coefficients n a) l ≡ 0ₖ l
    → second-term r n a k l ≡ 0ₖ l
  second-term-coefficient-zero r n a k l p with Dichotomyℕ (double n) k
  ... | inl (s , q) = cong (scaleₖ l (choose₂ r s)) p ∙ scaleₖ-zero l (choose₂ r s)
  ... | inr high = refl

  second-term-zero : (r n k l : ℕ) → second-term r n (0ₖ n) k l ≡ 0ₖ l
  second-term-zero r n k l = second-term-coefficient-zero r n (0ₖ n) k l
    (cong (λ v → coefficient (double n) v l) (coefficients-zero n) ∙ coefficient-zero (double n) l)

  second-term-below-input : (r n : ℕ) (a : EM ℤ/2 n) (k l : ℕ) → l < n
    → second-term r n a k l ≡ 0ₖ l
  second-term-below-input r n a k l p = second-term-coefficient-zero r n a k l (coefficient-negative n l p a)

  second-term-above-input : (r n : ℕ) (a : EM ℤ/2 n) (k l : ℕ) → double n < l
    → second-term r n a k l ≡ 0ₖ l
  second-term-above-input r n a k l p = second-term-coefficient-zero r n a k l
    (coefficient-above (double n) (coefficients n a) l p)

  second-term-binomial-zero : (r n s k l : ℕ) (q : s + double n ≡ k) (a : EM ℤ/2 n)
    → r < s → second-term r n a k l ≡ 0ₖ l
  second-term-binomial-zero r n s k l q a p = second-term-positive r n s k l q a
    ∙ cong (λ b → scaleₖ l b (coefficient (double n) (coefficients n a) l)) (choose₂-above-zero r s p)
