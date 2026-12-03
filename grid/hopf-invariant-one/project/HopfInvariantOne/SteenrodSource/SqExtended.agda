{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.SqExtended where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base using (Sq)
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.PowerAdditivity
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.Normalization

open PlusBis

-- The actual square in conventional index i, with standard n+i output
-- degree. The actual coefficient construction supplies the zero extension.
Sq⁺ : (n i : ℕ) → EM ℤ/2 n → EM ℤ/2 (n + i)
Sq⁺ n i x = C n x (n + i)

square-output-degree : (n i : ℕ) → i +' n ≡ n + i
square-output-degree n i = +'≡+ i n ∙ +-comm i n

abstract
  Sq⁺-bounded : (n i : ℕ) (p : i ≤ n) (x : EM ℤ/2 n)
    → Sq⁺ n i x ≡ subst (EM ℤ/2) (square-output-degree n i) (Sq n i p x)
  Sq⁺-bounded n i p x = coefficient-index (double n) (coefficients n x) (square-output-degree n i)
    ∙ cong (subst (EM ℤ/2) (square-output-degree n i)) (coefficient-square n i p x)

  Sq⁺-above : (n i : ℕ) → n < i → (x : EM ℤ/2 n) → Sq⁺ n i x ≡ 0ₖ (n + i)
  Sq⁺-above n i p x = coefficient-above (double n) (coefficients n x) (n + i)
    (subst (_< n + i) (sym (+'≡+ n n)) (<-+ˡ {k = n} p))

  Sq⁺-additive : (n i : ℕ) (x y : EM ℤ/2 n)
    → Sq⁺ n i (x +ₖ y) ≡ Sq⁺ n i x +ₖ Sq⁺ n i y
  Sq⁺-additive n i x y = coefficient-additive n x y (n + i)

  Sq⁺-zero : (n i : ℕ) → Sq⁺ n i (0ₖ n) ≡ 0ₖ (n + i)
  Sq⁺-zero n i = cong (λ v → coefficient (double n) v (n + i)) (coefficients-zero n)
    ∙ coefficient-zero (double n) (n + i)

  Sq⁺-top : (n : ℕ) (x : EM ℤ/2 n) → Sq⁺ n n x ≡ mul n n x x
  Sq⁺-top n x = coefficient-index (double n) (coefficients n x) (+'≡+ n n)
    ∙ cong (subst (EM ℤ/2) (+'≡+ n n))
        (coefficient-last (double n) (coefficients n x) ∙ coefficients-top n x)
    ∙ sym (mul-source n n x x)

  C-identity : (n : ℕ) (x : EM ℤ/2 n) → C n x n ≡ x
  C-identity n x = coefficient-square n 0 zero-≤ x ∙ Sq-normalization n zero-≤ x

  Sq⁺-identity : (n : ℕ) (x : EM ℤ/2 n)
    → subst (EM ℤ/2) (+-zero n) (Sq⁺ n 0 x) ≡ x
  Sq⁺-identity n x = fromPathP (cong (C n x) (+-zero n)) ∙ C-identity n x
