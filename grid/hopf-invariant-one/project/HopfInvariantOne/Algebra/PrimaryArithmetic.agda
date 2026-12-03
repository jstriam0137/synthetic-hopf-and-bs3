{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimaryArithmetic where

-- Uniform numerical input to the primary Adem obstruction.  Every positive
-- natural is either a power of two or admits an admissible positive split
-- with leading Pascal coefficient one.  No Steenrod operations or Adem
-- relation are assumed in this arithmetic module.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_; _∸_; doubleℕ)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.LucasParity
  using (double-is-two-times; choose₂-odd-double; choose₂-odd-odd-double)

PowerOfTwo : ℕ → Type
PowerOfTwo m = Σ[ j ∈ ℕ ] (m ≡ 2 ^ j)

record AdemSplit (m : ℕ) : Type where
  field
    b c : ℕ
    b-positive : 0 <ᵗ b
    c-positive : 0 <ᵗ c
    sum-equation : b + c ≡ m
    adem-bound : b <ᵗ 2 · c
    leading-coefficient : choose₂ (c ∸ 1) b ≡ true

double-positive : (n : ℕ) → 0 <ᵗ n → 0 <ᵗ doubleℕ n
double-positive zero positive = Empty.rec positive
double-positive (suc n) positive = tt

double-strict-monotone : (m n : ℕ)
  → m <ᵗ n → doubleℕ m <ᵗ doubleℕ n
double-strict-monotone m zero bound = Empty.rec bound
double-strict-monotone zero (suc n) bound = tt
double-strict-monotone (suc m) (suc n) bound = double-strict-monotone m n bound

double-additive : (m n : ℕ) → doubleℕ m + doubleℕ n ≡ doubleℕ (m + n)
double-additive zero n = refl
double-additive (suc m) n = cong (λ k → suc (suc k)) (double-additive m n)

double-adem-bound : (b c : ℕ) → b <ᵗ 2 · c → doubleℕ b <ᵗ 2 · doubleℕ c
double-adem-bound b c bound =
  subst (doubleℕ b <ᵗ_) (double-is-two-times (doubleℕ c))
    (double-strict-monotone b (doubleℕ c)
      (subst (b <ᵗ_) (sym (double-is-two-times c)) bound))

double-leading-coefficient : (b c : ℕ) → 0 <ᵗ c
  → choose₂ (c ∸ 1) b ≡ true
  → choose₂ (doubleℕ c ∸ 1) (doubleℕ b) ≡ true
double-leading-coefficient b zero positive coefficient = Empty.rec positive
double-leading-coefficient b (suc c) positive coefficient =
  choose₂-odd-double c b ∙ coefficient

double-split : {m : ℕ} → AdemSplit m → AdemSplit (doubleℕ m)
double-split split = record
  { b = doubleℕ b
  ; c = doubleℕ c
  ; b-positive = double-positive b b-positive
  ; c-positive = double-positive c c-positive
  ; sum-equation = double-additive b c ∙ cong doubleℕ sum-equation
  ; adem-bound = double-adem-bound b c adem-bound
  ; leading-coefficient = double-leading-coefficient b c c-positive leading-coefficient
  }
  where
  open AdemSplit split

odd-adem-bound : (n : ℕ) → 0 <ᵗ n → 1 <ᵗ 2 · doubleℕ n
odd-adem-bound zero positive = Empty.rec positive
odd-adem-bound (suc n) positive = tt

odd-leading-coefficient : (n : ℕ) → 0 <ᵗ n
  → choose₂ (doubleℕ n ∸ 1) 1 ≡ true
odd-leading-coefficient zero positive = Empty.rec positive
odd-leading-coefficient (suc n) positive =
  choose₂-odd-odd-double n 0 ∙ choose₂-zero-right n

odd-split : (n : ℕ) → 0 <ᵗ n → AdemSplit (suc (doubleℕ n))
odd-split n positive = record
  { b = 1
  ; c = doubleℕ n
  ; b-positive = tt
  ; c-positive = double-positive n positive
  ; sum-equation = refl
  ; adem-bound = odd-adem-bound n positive
  ; leading-coefficient = odd-leading-coefficient n positive
  }

-- Positive binary syntax avoids general recursion or a well-foundedness
-- axiom.  Its increment operation yields an encoding of every successor.
data BinaryPositive : Type where
  one : BinaryPositive
  twice : BinaryPositive → BinaryPositive
  twice-plus-one : BinaryPositive → BinaryPositive

value : BinaryPositive → ℕ
value one = 1
value (twice p) = doubleℕ (value p)
value (twice-plus-one p) = suc (doubleℕ (value p))

value-positive : (p : BinaryPositive) → 0 <ᵗ value p
value-positive one = tt
value-positive (twice p) = double-positive (value p) (value-positive p)
value-positive (twice-plus-one p) = tt

increment : BinaryPositive → BinaryPositive
increment one = twice one
increment (twice p) = twice-plus-one p
increment (twice-plus-one p) = twice (increment p)

value-increment : (p : BinaryPositive) → value (increment p) ≡ suc (value p)
value-increment one = refl
value-increment (twice p) = refl
value-increment (twice-plus-one p) = cong doubleℕ (value-increment p)

encode-successor : ℕ → BinaryPositive
encode-successor zero = one
encode-successor (suc n) = increment (encode-successor n)

value-encode-successor : (n : ℕ) → value (encode-successor n) ≡ suc n
value-encode-successor zero = refl
value-encode-successor (suc n) = value-increment (encode-successor n)
  ∙ cong suc (value-encode-successor n)

classify-binary : (p : BinaryPositive) → PowerOfTwo (value p) ⊎ AdemSplit (value p)
classify-binary one = inl (0 , refl)
classify-binary (twice p) with classify-binary p
... | inl (j , power) = inl (suc j ,
  double-is-two-times (value p) ∙ cong (2 ·_) power)
... | inr split = inr (double-split split)
classify-binary (twice-plus-one p) = inr (odd-split (value p) (value-positive p))

classify-positive : (m : ℕ) → 0 <ᵗ m → PowerOfTwo m ⊎ AdemSplit m
classify-positive zero positive = Empty.rec positive
classify-positive (suc n) positive =
  subst (λ m → PowerOfTwo m ⊎ AdemSplit m) (value-encode-successor n)
    (classify-binary (encode-successor n))

nonpower-split : (m : ℕ) → 0 <ᵗ m → (PowerOfTwo m → ⊥) → AdemSplit m
nonpower-split m positive not-power with classify-positive m positive
... | inl power = Empty.rec (not-power power)
... | inr split = split
