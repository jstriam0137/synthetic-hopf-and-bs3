{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.LucasParity where

-- Uniform mod-two Lucas structure for the actual executable Pascal rows.
-- The induction is over arbitrary naturals; no bounded table is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_; _≡ᵇ_; doubleℕ)
open import Cubical.Data.Nat.Properties using (+-zero; +-suc; ·-suc)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties
  using (⊕-assoc; ⊕-identityʳ; ⊕-invol)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.BooleanReflection
  using (choose₂; half; odd; submask; lucas6)
open import HopfInvariantOne.Algebra.BinomialParity
  using (choose₂-zero-right; choose₂-suc-suc)

xor-self : (b : Bool) → b ⊕ b ≡ false
xor-self false = refl
xor-self true = refl

xor-cancel-right : (a b : Bool) → (a ⊕ b) ⊕ b ≡ a
xor-cancel-right a b = sym (⊕-assoc a b b)
  ∙ cong (a ⊕_) (xor-self b) ∙ ⊕-identityʳ a

xor-cancel-middle : (a b c : Bool) → (a ⊕ b) ⊕ (b ⊕ c) ≡ a ⊕ c
xor-cancel-middle a b c = sym (⊕-assoc a b (b ⊕ c))
  ∙ cong (a ⊕_) (⊕-invol b c)

-- Two Pascal steps leave only the two outer coefficients in characteristic 2.
choose₂-two-steps : (n k : ℕ)
  → choose₂ (suc (suc n)) (suc (suc k))
    ≡ choose₂ n (suc (suc k)) ⊕ choose₂ n k
choose₂-two-steps n k = choose₂-suc-suc (suc n) (suc k)
  ∙ cong₂ _⊕_ (choose₂-suc-suc n (suc k)) (choose₂-suc-suc n k)
  ∙ xor-cancel-middle (choose₂ n (suc (suc k)))
      (choose₂ n (suc k)) (choose₂ n k)

choose₂-two-steps-one : (n : ℕ)
  → choose₂ (suc (suc n)) 1 ≡ choose₂ n 1
choose₂-two-steps-one n = choose₂-suc-suc (suc n) 0
  ∙ cong₂ _⊕_ (choose₂-suc-suc n 0) (choose₂-zero-right (suc n))
  ∙ cong (λ z → (choose₂ n 1 ⊕ z) ⊕ true) (choose₂-zero-right n)
  ∙ xor-cancel-right (choose₂ n 1) true

choose₂-double-double : (n k : ℕ)
  → choose₂ (doubleℕ n) (doubleℕ k) ≡ choose₂ n k
choose₂-double-double zero zero = refl
choose₂-double-double zero (suc k) = refl
choose₂-double-double (suc n) zero =
  choose₂-zero-right (doubleℕ (suc n)) ∙ sym (choose₂-zero-right (suc n))
choose₂-double-double (suc n) (suc k) =
  choose₂-two-steps (doubleℕ n) (doubleℕ k)
  ∙ cong₂ _⊕_ (choose₂-double-double n (suc k)) (choose₂-double-double n k)
  ∙ sym (choose₂-suc-suc n k)

choose₂-double-odd : (n k : ℕ)
  → choose₂ (doubleℕ n) (suc (doubleℕ k)) ≡ false
choose₂-double-odd zero k = refl
choose₂-double-odd (suc n) zero =
  choose₂-two-steps-one (doubleℕ n) ∙ choose₂-double-odd n zero
choose₂-double-odd (suc n) (suc k) =
  choose₂-two-steps (doubleℕ n) (suc (doubleℕ k))
  ∙ cong₂ _⊕_ (choose₂-double-odd n (suc k)) (choose₂-double-odd n k)

choose₂-odd-double : (n k : ℕ)
  → choose₂ (suc (doubleℕ n)) (doubleℕ k) ≡ choose₂ n k
choose₂-odd-double n zero =
  choose₂-zero-right (suc (doubleℕ n)) ∙ sym (choose₂-zero-right n)
choose₂-odd-double n (suc k) = choose₂-suc-suc (doubleℕ n) (suc (doubleℕ k))
  ∙ cong₂ _⊕_ (choose₂-double-double n (suc k)) (choose₂-double-odd n k)
  ∙ ⊕-identityʳ (choose₂ n (suc k))

choose₂-odd-odd-double : (n k : ℕ)
  → choose₂ (suc (doubleℕ n)) (suc (doubleℕ k)) ≡ choose₂ n k
choose₂-odd-odd-double n k = choose₂-suc-suc (doubleℕ n) (doubleℕ k)
  ∙ cong₂ _⊕_ (choose₂-double-odd n k) (choose₂-double-double n k)

-- Arithmetic forms, stated with ordinary multiplication and addition.
double-is-two-times : (n : ℕ) → doubleℕ n ≡ 2 · n
double-is-two-times zero = refl
double-is-two-times (suc n) = cong (λ m → suc (suc m)) (double-is-two-times n)
  ∙ sym (·-suc 2 n)

two-times-plus-one : (n : ℕ) → 2 · n + 1 ≡ suc (doubleℕ n)
two-times-plus-one n = +-suc (2 · n) 0
  ∙ cong suc (+-zero (2 · n) ∙ sym (double-is-two-times n))

choose₂-even-even : (n k : ℕ) → choose₂ (2 · n) (2 · k) ≡ choose₂ n k
choose₂-even-even n k = cong₂ choose₂
  (sym (double-is-two-times n)) (sym (double-is-two-times k))
  ∙ choose₂-double-double n k

choose₂-even-odd : (n k : ℕ) → choose₂ (2 · n) (2 · k + 1) ≡ false
choose₂-even-odd n k = cong₂ choose₂
  (sym (double-is-two-times n)) (two-times-plus-one k)
  ∙ choose₂-double-odd n k

choose₂-odd-even : (n k : ℕ) → choose₂ (2 · n + 1) (2 · k) ≡ choose₂ n k
choose₂-odd-even n k = cong₂ choose₂
  (two-times-plus-one n) (sym (double-is-two-times k))
  ∙ choose₂-odd-double n k

choose₂-odd-odd : (n k : ℕ) → choose₂ (2 · n + 1) (2 · k + 1) ≡ choose₂ n k
choose₂-odd-odd n k = cong₂ choose₂
  (two-times-plus-one n) (two-times-plus-one k)
  ∙ choose₂-odd-odd-double n k

-- A binary digit and its tail are used only to prove the general recursion;
-- the coefficient remains the original Pascal-row choose₂ throughout.
with-bit : Bool → ℕ → ℕ
with-bit false n = doubleℕ n
with-bit true n = suc (doubleℕ n)

half-double : (n : ℕ) → half (doubleℕ n) ≡ n
half-double zero = refl
half-double (suc n) = cong suc (half-double n)

half-odd-double : (n : ℕ) → half (suc (doubleℕ n)) ≡ n
half-odd-double zero = refl
half-odd-double (suc n) = cong suc (half-odd-double n)

odd-double : (n : ℕ) → odd (doubleℕ n) ≡ false
odd-double zero = refl
odd-double (suc n) = odd-double n

odd-odd-double : (n : ℕ) → odd (suc (doubleℕ n)) ≡ true
odd-odd-double zero = refl
odd-odd-double (suc n) = odd-odd-double n

half-with-bit : (b : Bool) (n : ℕ) → half (with-bit b n) ≡ n
half-with-bit false n = half-double n
half-with-bit true n = half-odd-double n

odd-with-bit : (b : Bool) (n : ℕ) → odd (with-bit b n) ≡ b
odd-with-bit false n = odd-double n
odd-with-bit true n = odd-odd-double n

choose₂-with-bits : (a b : Bool) (n k : ℕ)
  → choose₂ (with-bit a n) (with-bit b k)
    ≡ ((not b) or a) and choose₂ n k
choose₂-with-bits false false n k = choose₂-double-double n k
choose₂-with-bits false true n k = choose₂-double-odd n k
choose₂-with-bits true false n k = choose₂-odd-double n k
choose₂-with-bits true true n k = choose₂-odd-odd-double n k

binary-decomposition : (n : ℕ)
  → Σ[ tail ∈ ℕ ] Σ[ digit ∈ Bool ] (n ≡ with-bit digit tail)
binary-decomposition zero = 0 , false , refl
binary-decomposition (suc zero) = 0 , true , refl
binary-decomposition (suc (suc n)) with binary-decomposition n
... | tail , false , p = suc tail , false , cong (λ m → suc (suc m)) p
... | tail , true , p = suc tail , true , cong (λ m → suc (suc m)) p

lucas-step-at-bits : (a b : Bool) (n k : ℕ)
  → choose₂ (with-bit a n) (with-bit b k)
    ≡ ((not (odd (with-bit b k))) or odd (with-bit a n))
        and choose₂ (half (with-bit a n)) (half (with-bit b k))
lucas-step-at-bits a b n k = choose₂-with-bits a b n k
  ∙ cong₂ _and_
      (sym (cong₂ _or_ (cong not (odd-with-bit b k)) (odd-with-bit a n)))
      (sym (cong₂ choose₂ (half-with-bit a n) (half-with-bit b k)))

-- Uniform one-bit Lucas recursion, including all zero/out-of-range cases.
lucas-recursion : (n k : ℕ)
  → choose₂ n k ≡ ((not (odd k)) or odd n) and choose₂ (half n) (half k)
lucas-recursion n k with binary-decomposition n | binary-decomposition k
... | n' , a , p | k' , b , q = cong₂ choose₂ p q
  ∙ lucas-step-at-bits a b n' k'
  ∙ sym (cong₂ (λ n k → ((not (odd k)) or odd n) and choose₂ (half n) (half k)) p q)

-- The fuelled executable submask is correct whenever its second argument
-- has no remaining high bits.  This condition is uniform in the fuel and
-- places no bound at all on the first argument.
FitsBits : ℕ → ℕ → Type
FitsBits zero k = k ≡ 0
FitsBits (suc fuel) k = FitsBits fuel (half k)

submask-correct : (fuel n k : ℕ) → FitsBits fuel k → submask fuel n k ≡ choose₂ n k
submask-correct zero n k p = cong (_≡ᵇ 0) p
  ∙ sym (cong (choose₂ n) p ∙ choose₂-zero-right n)
submask-correct (suc fuel) n k fits =
  cong (((not (odd k)) or odd n) and_) (submask-correct fuel (half n) (half k) fits)
  ∙ sym (lucas-recursion n k)

-- Convert the bit-length condition to the ordinary numerical cutoff.
half-less-double : (k m : ℕ) → k <ᵗ doubleℕ m → half k <ᵗ m
half-less-double k zero p = Empty.rec p
half-less-double zero (suc m) p = tt
half-less-double (suc zero) (suc m) p = tt
half-less-double (suc (suc k)) (suc m) p = half-less-double k m p

less-one-is-zero : (k : ℕ) → k <ᵗ 1 → k ≡ 0
less-one-is-zero zero p = refl
less-one-is-zero (suc k) p = Empty.rec p

below-power-fits : (fuel k : ℕ) → k <ᵗ 2 ^ fuel → FitsBits fuel k
below-power-fits zero k p = less-one-is-zero k p
below-power-fits (suc fuel) k p = below-power-fits fuel (half k)
  (half-less-double k (2 ^ fuel)
    (subst (k <ᵗ_) (sym (double-is-two-times (2 ^ fuel))) p))

submask-below-power : (fuel n k : ℕ) → k <ᵗ 2 ^ fuel
  → submask fuel n k ≡ choose₂ n k
submask-below-power fuel n k p = submask-correct fuel n k (below-power-fits fuel k p)

-- The former finite six-bit check is now a corollary of a uniform theorem.
-- The first argument n is arbitrary; only the inspected column needs <64.
lucas6-below64 : (n k : ℕ) → k <ᵗ 64 → lucas6 n k ≡ choose₂ n k
lucas6-below64 n k = submask-below-power 6 n k
