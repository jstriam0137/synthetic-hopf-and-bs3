{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.QuadraticBinomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (⊕-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right; choose₂-suc-suc)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientShifts
open import HopfInvariantOne.SteenrodSource.PowerPolynomial

scaleₖ : (n : ℕ) → Bool → EM ℤ/2 n → EM ℤ/2 n
scaleₖ n false a = 0ₖ n
scaleₖ n true a = a

abstract
  scaleₖ-xor : (n : ℕ) (b c : Bool) (a : EM ℤ/2 n)
    → scaleₖ n (b ⊕ c) a ≡ scaleₖ n b a +ₖ scaleₖ n c a
  scaleₖ-xor n false c a = sym (lUnitₖ n (scaleₖ n c a))
  scaleₖ-xor n true false a = sym (rUnitₖ n a)
  scaleₖ-xor n true true a = sym (+ₖ≡id-ℤ/2 n a)

  mul-scaleₖ : (n : ℕ) (u : EM ℤ/2 1) (b : Bool) (a : EM ℤ/2 n)
    → mul 1 n u (scaleₖ n b a) ≡ scaleₖ (suc n) b (mul 1 n u a)
  mul-scaleₖ n u false a = mul-zero-right 1 n u
  mul-scaleₖ n u true a = refl

  quadratic-coefficient-zero : (n : ℕ) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n)
    → coefficient (2 + n) (quadratic-step n u v) 0 ≡ coefficient n v 0
  quadratic-coefficient-zero n u v =
    coefficient-raise (suc n) (add-vector (suc n) (shift-one n u v) (raise-total n v)) 0
    ∙ coefficient-add (suc n) (shift-one n u v) (raise-total n v) 0
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 0}) (coefficient-shift-zero n u v) (coefficient-raise n v 0)
    ∙ lUnitₖ {G = ℤ/2} 0 (coefficient n v 0)

  quadratic-coefficient-suc : (n : ℕ) (u : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (2 + n) (quadratic-step n u v) (suc k)
      ≡ mul 1 k u (coefficient n v k) +ₖ coefficient n v (suc k)
  quadratic-coefficient-suc n u v k =
    coefficient-raise (suc n) (add-vector (suc n) (shift-one n u v) (raise-total n v)) (suc k)
    ∙ coefficient-add (suc n) (shift-one n u v) (raise-total n v) (suc k)
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc k}) (coefficient-shift-suc n u v k) (coefficient-raise n v (suc k))

-- (t²+ut)^r times an arbitrary polynomial, by an independently specified
-- finite iteration of the quadratic substitution step.
quadratic-iterate : (r n : ℕ) → EM ℤ/2 1 → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (doubleℕ r + n)
quadratic-iterate zero n u v = v
quadratic-iterate (suc r) n u v = quadratic-step (doubleℕ r + n) u (quadratic-iterate r n u v)

abstract
  quadratic-monomial-below : (r n : ℕ) (u : EM ℤ/2 1) (a : EM ℤ/2 n) (k : ℕ)
    → k < n
    → coefficient (doubleℕ r + n) (quadratic-iterate r n u (constant-vector n a)) k ≡ 0ₖ k
  quadratic-monomial-below zero n u a k p = coefficient-constant-below n a k p
  quadratic-monomial-below (suc r) n u a zero p =
    quadratic-coefficient-zero (doubleℕ r + n) u (quadratic-iterate r n u (constant-vector n a))
    ∙ quadratic-monomial-below r n u a 0 p
  quadratic-monomial-below (suc r) n u a (suc k) p =
    quadratic-coefficient-suc (doubleℕ r + n) u (quadratic-iterate r n u (constant-vector n a)) k
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc k})
        (cong (mul 1 k u) (quadratic-monomial-below r n u a k (<-weaken p)) ∙ mul-zero-right 1 k u)
        (quadratic-monomial-below r n u a (suc k) p)
    ∙ rUnitₖ (suc k) (0ₖ (suc k))

  quadratic-monomial-base : (r n : ℕ) (u : EM ℤ/2 1) (a : EM ℤ/2 n)
    → coefficient (doubleℕ r + n) (quadratic-iterate r n u (constant-vector n a)) n ≡ a
  quadratic-monomial-base zero n u a = coefficient-constant-top n a
  quadratic-monomial-base (suc r) zero u a =
    quadratic-coefficient-zero (doubleℕ r + 0) u (quadratic-iterate r 0 u (constant-vector 0 a))
    ∙ quadratic-monomial-base r 0 u a
  quadratic-monomial-base (suc r) (suc n) u a =
    quadratic-coefficient-suc (doubleℕ r + suc n) u (quadratic-iterate r (suc n) u (constant-vector (suc n) a)) n
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc n})
        (cong (mul 1 n u) (quadratic-monomial-below r (suc n) u a n (0 , refl)) ∙ mul-zero-right 1 n u)
        (quadratic-monomial-base r (suc n) u a)
    ∙ lUnitₖ (suc n) a

  -- Exact binomial coefficient of the actual quadratic substitution.
  -- This holds for every s; choose₂ provides its proven zero tails.
  quadratic-monomial-coefficient : (r n s : ℕ) (u : EM ℤ/2 1) (a : EM ℤ/2 n)
    → coefficient (doubleℕ r + n) (quadratic-iterate r n u (constant-vector n a)) (s + n)
      ≡ scaleₖ (s + n) (choose₂ r s) (linear-power s n u a)
  quadratic-monomial-coefficient r n zero u a = quadratic-monomial-base r n u a
    ∙ sym (cong (λ b → scaleₖ n b a) (choose₂-zero-right r))
  quadratic-monomial-coefficient zero n (suc s) u a =
    coefficient-above n (constant-vector n a) (suc (s + n)) (s , +-suc s n)
  quadratic-monomial-coefficient (suc r) n (suc s) u a =
    quadratic-coefficient-suc (doubleℕ r + n) u (quadratic-iterate r n u (constant-vector n a)) (s + n)
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc (s + n)})
        (cong (mul 1 (s + n) u) (quadratic-monomial-coefficient r n s u a)
          ∙ mul-scaleₖ (s + n) u (choose₂ r s) (linear-power s n u a))
        (quadratic-monomial-coefficient r n (suc s) u a)
    ∙ sym (scaleₖ-xor (suc (s + n)) (choose₂ r s) (choose₂ r (suc s)) (linear-power (suc s) n u a))
    ∙ cong (λ b → scaleₖ (suc (s + n)) b (linear-power (suc s) n u a))
        (⊕-comm (choose₂ r s) (choose₂ r (suc s)) ∙ sym (choose₂-suc-suc r s))
