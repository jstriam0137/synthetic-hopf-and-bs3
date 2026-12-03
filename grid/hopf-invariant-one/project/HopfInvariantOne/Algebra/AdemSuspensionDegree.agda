{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemSuspensionDegree where

-- A constructive, explicit choice of a sufficiently large special input
-- degree for the master-relation argument. This is purely arithmetic.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_; _∸_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Nat.Order.Inductive using
  (_<ᵗ_; _≤ᵗ_; ≤ᵗ→≤; <ᵗ→<; <→<ᵗ)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Algebra.AdemBinomial
import HopfInvariantOne.Algebra.LucasParity as Lucas

private
  positive-power : (k : ℕ) → 0 <ᵗ power k
  positive-power k = subst (0 <ᵗ_) (successor-ones k) tt

  right-positive : (a b : ℕ) → 0 <ᵗ b → a <ᵗ a + b
  right-positive zero b p = p
  right-positive (suc a) b p = right-positive a b p

  double-sum : (n : ℕ) → doubleℕ n ≡ n + n
  double-sum n = Lucas.double-is-two-times n ∙ cong (n +_) (Nat.+-zero n)

  below-power : (n : ℕ) → n <ᵗ power n
  below-power zero = tt
  below-power (suc n) = <→<ᵗ {n = suc n} {m = doubleℕ (power n)}
    (O.≤<-trans {l = suc n} {m = power n} {n = doubleℕ (power n)}
      (<ᵗ→< {n = n} {m = power n} (below-power n))
      (<ᵗ→< {n = power n} {m = doubleℕ (power n)}
        (subst (power n <ᵗ_) (sym (double-sum (power n)))
          (right-positive (power n) (power n) (positive-power n)))))

power-dominates : (n : ℕ) → n <ᵗ 2 ^ n
power-dominates n = subst (n <ᵗ_) (power-agrees n) (below-power n)

special-degree-as-sum : (b k : ℕ) → special-degree b k ≡ b + ones k
special-degree-as-sum b k = cong (λ n → (b + n) ∸ 1)
  (sym (power-agrees k) ∙ sym (successor-ones k))
  ∙ cong (_∸ 1) (Nat.+-suc b (ones k))

module Choice (input a b : ℕ) where
  exponent : ℕ
  exponent = input + suc (2 · a)

  degree : ℕ
  degree = special-degree b exponent

  private
    twice-below-exponent : 2 · a O.≤ exponent
    twice-below-exponent = O.≤-trans
      (O.≤-sucℕ {n = 2 · a})
      (O.≤SumRight {n = suc (2 · a)} {k = input})

    operation-below-exponent : a O.≤ exponent
    operation-below-exponent = O.≤-trans
      (subst (a O.≤_) (sym (cong (a +_) (Nat.+-zero a)))
        (O.≤SumLeft {n = a} {k = a})) twice-below-exponent

  operation-below-power : a <ᵗ 2 ^ exponent
  operation-below-power = <→<ᵗ {n = a} {m = 2 ^ exponent}
    (O.≤<-trans {l = a} {m = exponent} {n = 2 ^ exponent}
      operation-below-exponent
      (<ᵗ→< {n = exponent} {m = 2 ^ exponent} (power-dominates exponent)))

  input-below-power : input <ᵗ 2 ^ exponent
  input-below-power = <→<ᵗ {n = input} {m = 2 ^ exponent}
    (O.≤<-trans {l = input} {m = exponent} {n = 2 ^ exponent}
      (O.≤SumLeft {n = input} {k = suc (2 · a)})
      (<ᵗ→< {n = exponent} {m = 2 ^ exponent} (power-dominates exponent)))

  twice-operation-below-power : 2 · a <ᵗ 2 ^ exponent
  twice-operation-below-power = <→<ᵗ {n = 2 · a} {m = 2 ^ exponent}
    (O.≤<-trans {l = 2 · a} {m = exponent} {n = 2 ^ exponent}
      twice-below-exponent
      (<ᵗ→< {n = exponent} {m = 2 ^ exponent} (power-dominates exponent)))

  private
    bounded-by-ones : (n : ℕ) → n <ᵗ 2 ^ exponent → n O.≤ ones exponent
    bounded-by-ones n bound = ≤ᵗ→≤ {n = n} {m = ones exponent}
      (subst (n <ᵗ_) (sym (power-agrees exponent) ∙ sym (successor-ones exponent)) bound)

  above-input : input O.≤ degree
  above-input = subst (input O.≤_) (sym (special-degree-as-sum b exponent))
    (O.≤-trans (bounded-by-ones input input-below-power)
      (O.≤SumRight {n = ones exponent} {k = b}))

  above-operation-sum : a + b O.≤ degree
  above-operation-sum = subst (λ n → a + b O.≤ n)
    (Nat.+-comm (ones exponent) b ∙ sym (special-degree-as-sum b exponent))
    (O.≤-+ʳ {m = a} {n = ones exponent} {k = b}
      (bounded-by-ones a operation-below-power))

  above-double-operation-sum : 2 · a + b O.≤ degree
  above-double-operation-sum = subst (λ n → 2 · a + b O.≤ n)
    (Nat.+-comm (ones exponent) b ∙ sym (special-degree-as-sum b exponent))
    (O.≤-+ʳ {m = 2 · a} {n = ones exponent} {k = b}
      (bounded-by-ones (2 · a) twice-operation-below-power))
