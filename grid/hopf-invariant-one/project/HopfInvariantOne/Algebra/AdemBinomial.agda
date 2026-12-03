{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemBinomial where

-- Uniform Pascal-parity identities used to extract conventional Adem
-- from the actual total-power master relation after suspension to
-- N = b + 2^k - 1. No operation identity is assumed in this arithmetic.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_; _∸_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Nat.Order.Inductive using
  (_<ᵗ_; _≤ᵗ_; ≤ᵗ→≤; <ᵗ→<; <→<ᵗ)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty using (⊥)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; odd; half)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
import HopfInvariantOne.Algebra.LucasParity as L

power : ℕ → ℕ
power zero = 1
power (suc k) = doubleℕ (power k)

ones : ℕ → ℕ
ones zero = 0
ones (suc k) = suc (doubleℕ (ones k))

power-agrees : (k : ℕ) → power k ≡ 2 ^ k
power-agrees zero = refl
power-agrees (suc k) = L.double-is-two-times (power k) ∙ cong (2 ·_) (power-agrees k)

successor-ones : (k : ℕ) → suc (ones k) ≡ power k
successor-ones zero = refl
successor-ones (suc k) = cong doubleℕ (successor-ones k)

pred-power : (k : ℕ) → power k ∸ 1 ≡ ones k
pred-power k = sym (cong (_∸ 1) (successor-ones k))

private
  double-add : (a b : ℕ) → doubleℕ a + doubleℕ b ≡ doubleℕ (a + b)
  double-add zero b = refl
  double-add (suc a) b = cong (λ n → suc (suc n)) (double-add a b)

  double-injective : {a b : ℕ} → doubleℕ a ≡ doubleℕ b → a ≡ b
  double-injective {a} {b} p = sym (L.half-double a) ∙ cong half p ∙ L.half-double b

  even-not-odd : (a b : ℕ) → doubleℕ a ≡ suc (doubleℕ b) → ⊥
  even-not-odd a b p = false≢true
    (sym (L.odd-double a) ∙ cong odd p ∙ L.odd-odd-double b)

  double-positive-reflects : (n : ℕ) → 0 <ᵗ doubleℕ n → 0 <ᵗ n
  double-positive-reflects zero p = Empty.rec p
  double-positive-reflects (suc n) p = tt

  shifted-bit : (b : Bool) (n p : ℕ)
    → L.with-bit b n + doubleℕ p ≡ L.with-bit b (n + p)
  shifted-bit false n p = double-add n p
  shifted-bit true n p = cong suc (double-add n p)

-- If a+b has exactly k low bits all equal to one, a and b have
-- complementary low bits. A positive b is therefore not a submask of a.
complement-choose : (k a b : ℕ) → a + b ≡ ones k → 0 <ᵗ b → choose₂ a b ≡ false
complement-choose zero a zero total positive = Empty.rec positive
complement-choose zero a (suc b) total positive =
  Empty.rec (Nat.snotz (sym (Nat.+-suc a b) ∙ total))
complement-choose (suc k) a b total positive
  with L.binary-decomposition a | L.binary-decomposition b
... | a′ , digitA , pa | b′ , digitB , pb =
  cong₂ choose₂ pa pb ∙ cases digitA digitB a′ b′
    (sym (cong₂ _+_ pa pb) ∙ total) (subst (0 <ᵗ_) pb positive)
  where
  cases : (digitA digitB : Bool) (a′ b′ : ℕ)
    → L.with-bit digitA a′ + L.with-bit digitB b′ ≡ ones (suc k)
    → 0 <ᵗ L.with-bit digitB b′
    → choose₂ (L.with-bit digitA a′) (L.with-bit digitB b′) ≡ false
  cases false false a′ b′ total positive =
    Empty.rec (even-not-odd (a′ + b′) (ones k) (sym (double-add a′ b′) ∙ total))
  cases false true a′ b′ total positive = L.choose₂-double-odd a′ b′
  cases true false a′ b′ total positive = L.choose₂-odd-double a′ b′
    ∙ complement-choose k a′ b′
        (double-injective (Nat.injSuc (sym (cong suc (double-add a′ b′)) ∙ total)))
        (double-positive-reflects b′ positive)
  cases true true a′ b′ total positive = Empty.rec
    (even-not-odd (suc (a′ + b′)) (ones k)
      (sym (cong suc (Nat.+-suc (doubleℕ a′) (doubleℕ b′))
        ∙ cong (λ n → suc (suc n)) (double-add a′ b′)) ∙ total))

complement-binomial : (k ell : ℕ) → 0 <ᵗ ell → ell <ᵗ power k
  → choose₂ ((power k ∸ 1) ∸ ell) ell ≡ false
complement-binomial k ell positive bound = cong (λ n → choose₂ (n ∸ ell) ell) (pred-power k)
  ∙ complement-choose k (ones k ∸ ell) ell
      (O.≤-∸-+-cancel {m = ell} {n = ones k}
        (≤ᵗ→≤ {n = ell} {m = ones k} (subst (ell <ᵗ_) (sym (successor-ones k)) bound))) positive

-- Every inspected coefficient below 2^k depends only on the k low bits
-- of the upper argument; adding 2^k leaves it unchanged.
choose-periodic : (k n r : ℕ) → r <ᵗ power k
  → choose₂ (n + power k) r ≡ choose₂ n r
choose-periodic zero n r bound =
  cong (choose₂ (n + 1)) (L.less-one-is-zero r bound)
  ∙ choose₂-zero-right (n + 1) ∙ sym (choose₂-zero-right n)
  ∙ sym (cong (choose₂ n) (L.less-one-is-zero r bound))
choose-periodic (suc k) n r bound
  with L.binary-decomposition n | L.binary-decomposition r
... | n′ , digitN , pn | r′ , digitR , pr =
  cong₂ choose₂ (cong (_+ power (suc k)) pn) pr
  ∙ cong (λ z → choose₂ z (L.with-bit digitR r′)) (shifted-bit digitN n′ (power k))
  ∙ L.choose₂-with-bits digitN digitR (n′ + power k) r′
  ∙ cong (((not digitR) or digitN) and_)
      (choose-periodic k n′ r′
        (subst (_<ᵗ power k) (L.half-with-bit digitR r′)
          (L.half-less-double (L.with-bit digitR r′) (power k)
            (subst (_<ᵗ power (suc k)) pr bound))))
  ∙ sym (L.choose₂-with-bits digitN digitR n′ r′)
  ∙ sym (cong₂ choose₂ pn pr)

choose₂-power-periodic : (k n r : ℕ) → r <ᵗ 2 ^ k
  → choose₂ (n + 2 ^ k) r ≡ choose₂ n r
choose₂-power-periodic k n r bound = cong (λ z → choose₂ (n + z) r) (sym (power-agrees k))
  ∙ choose-periodic k n r (subst (r <ᵗ_) (sym (power-agrees k)) bound)

choose₂-complement-vanishes : (k ell : ℕ) → 0 <ᵗ ell → ell <ᵗ 2 ^ k
  → choose₂ (((2 ^ k) ∸ 1) ∸ ell) ell ≡ false
choose₂-complement-vanishes k ell positive bound =
  cong (λ z → choose₂ ((z ∸ 1) ∸ ell) ell) (sym (power-agrees k))
  ∙ complement-binomial k ell positive (subst (ell <ᵗ_) (sym (power-agrees k)) bound)

subtract-sum : (n a b : ℕ) → (n ∸ a) ∸ b ≡ n ∸ (a + b)
subtract-sum n zero b = refl
subtract-sum zero (suc a) b = Nat.zero∸ b
subtract-sum (suc n) (suc a) b = subtract-sum n a b

special-degree : ℕ → ℕ → ℕ
special-degree b k = (b + 2 ^ k) ∸ 1

special-left-upper : (b k : ℕ) → special-degree b k ∸ b ≡ (2 ^ k) ∸ 1
special-left-upper b k = subtract-sum (b + 2 ^ k) 1 b
  ∙ cong ((b + 2 ^ k) ∸_) (Nat.+-comm 1 b)
  ∙ Nat.∸-cancelˡ b (2 ^ k) 1

special-left-coefficient : (b k ell : ℕ) → 0 <ᵗ ell → ell <ᵗ 2 ^ k
  → choose₂ ((special-degree b k ∸ b) ∸ ell) ell ≡ false
special-left-coefficient b k ell positive bound =
  cong (λ n → choose₂ (n ∸ ell) ell) (special-left-upper b k)
  ∙ choose₂-complement-vanishes k ell positive bound

special-right-upper : (b k j : ℕ) → j <ᵗ b
  → special-degree b k ∸ j ≡ (b ∸ suc j) + 2 ^ k
special-right-upper b k j bound = subtract-sum (b + 2 ^ k) 1 j
  ∙ cong (_∸ suc j) (Nat.+-comm b (2 ^ k))
  ∙ sym (O.≤-+∸ {m = suc j} {n = b} {k = 2 ^ k} (<ᵗ→< bound))
  ∙ Nat.+-comm (2 ^ k) (b ∸ suc j)

special-right-coefficient : (a b k j : ℕ) → a <ᵗ 2 ^ k → j <ᵗ b
  → choose₂ (special-degree b k ∸ j) (a ∸ (2 · j))
    ≡ choose₂ (b ∸ suc j) (a ∸ (2 · j))
special-right-coefficient a b k j below-power below-b =
  cong (λ n → choose₂ n (a ∸ (2 · j))) (special-right-upper b k j below-b)
  ∙ choose₂-power-periodic k (b ∸ suc j) (a ∸ (2 · j))
      (<→<ᵗ {n = a ∸ (2 · j)} {m = 2 ^ k}
        (O.≤<-trans {l = a ∸ (2 · j)} {m = a} {n = 2 ^ k}
          (O.∸-≤ a (2 · j)) (<ᵗ→< {n = a} {m = 2 ^ k} below-power)))
