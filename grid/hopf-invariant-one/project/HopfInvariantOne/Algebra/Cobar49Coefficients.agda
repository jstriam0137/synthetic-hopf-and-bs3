{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Coefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _·_; _<ᵇ_)
open import Cubical.Data.Nat.Order using
  (_<_; <-suc; <-trans; pred-≤-pred; ≤<-trans)
open import Cubical.Data.Bool.Base
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Check
open import HopfInvariantOne.Algebra.Cobar49Enumeration
open import HopfInvariantOne.Algebra.Cobar49Support

lucas6-correct-bounded : (a i : ℕ) → a < 50 → i < 50 → lucas6 a i ≡ choose₂ a i
lucas6-correct-bounded a i aBound iBound =
  sym (λ j → lucas6 (pa j) (pi j))
  ∙ lucas6-correct ai ii
  ∙ (λ j → choose₂ (pa j) (pi j))
  where
  ai = indexOf 50 a (lessBoolean aBound)
  ii = indexOf 50 i (lessBoolean iBound)
  pa = number-indexOf 50 a (lessBoolean aBound)
  pi = number-indexOf 50 i (lessBoolean iBound)

parityBelow-cong : (n : ℕ) (f g : ℕ → Bool)
  → ((i : ℕ) → i < n → f i ≡ g i)
  → parityBelow n f ≡ parityBelow n g
parityBelow-cong zero f g pointwise = refl
parityBelow-cong (suc n) f g pointwise =
  cong₂ _⊕_ (pointwise n <-suc)
    (parityBelow-cong n f g (λ i bound → pointwise i (<-trans bound <-suc)))

splitValuePascal : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool
splitValuePascal f a b = parityBelow (suc a) λ i →
  (choose₂ a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
  and f (i + 2 · b) ((a ∸ i) + b)

-- The main direct bridge to the binomial theorem: the optimized checker
-- computes exactly the Pascal-recurrence coefficients throughout its range.
splitValue-choose₂ : (f : ℕ → ℕ → Bool) (a b : ℕ) → a < 50
  → splitValue f a b ≡ splitValuePascal f a b
splitValue-choose₂ f a b bound = parityBelow-cong (suc a) leftSide rightSide
  (λ i iBound →
    cong (λ z → (z and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
      and f (i + 2 · b) ((a ∸ i) + b))
      (lucas6-correct-bounded a i bound (≤<-trans (pred-≤-pred iBound) bound)))
  where
  leftSide : ℕ → Bool
  leftSide i =
    (lucas6 a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
      and f (i + 2 · b) ((a ∸ i) + b)
  rightSide : ℕ → Bool
  rightSide i =
    (choose₂ a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
      and f (i + 2 · b) ((a ∸ i) + b)

remove-unit-guard : (f : ℕ → ℕ → Bool)
  → ((r : ℕ) → f 0 r ≡ false) → ((l : ℕ) → f l 0 ≡ false)
  → (coefficient : Bool) (l r : ℕ)
  → (coefficient and ((0 <ᵇ l) and (0 <ᵇ r))) and f l r
    ≡ coefficient and f l r
remove-unit-guard f zeroLeft zeroRight false l r = refl
remove-unit-guard f zeroLeft zeroRight true zero r = sym (zeroLeft r)
remove-unit-guard f zeroLeft zeroRight true (suc l) zero = sym (zeroRight (suc l))
remove-unit-guard f zeroLeft zeroRight true (suc l) (suc r) = refl

unreducedSplitValue : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool
unreducedSplitValue f a b = parityBelow (suc a) λ i →
  choose₂ a i and f (i + 2 · b) ((a ∸ i) + b)

-- Since the certificate is zero on a tensor with a unit in any slot,
-- normalization removes only terms already annihilated by the functional.
splitValue-unreduced-binomial : (f : ℕ → ℕ → Bool) (a b : ℕ) → a < 50
  → ((r : ℕ) → f 0 r ≡ false) → ((l : ℕ) → f l 0 ≡ false)
  → splitValue f a b ≡ unreducedSplitValue f a b
splitValue-unreduced-binomial f a b bound zeroLeft zeroRight =
  splitValue-choose₂ f a b bound
  ∙ parityBelow-cong (suc a)
      (λ i → (choose₂ a i and ((0 <ᵇ (i + 2 · b)) and (0 <ᵇ ((a ∸ i) + b))))
        and f (i + 2 · b) ((a ∸ i) + b))
      (λ i → choose₂ a i and f (i + 2 · b) ((a ∸ i) + b))
      (λ i iBound → remove-unit-guard f zeroLeft zeroRight (choose₂ a i)
        (i + 2 · b) ((a ∸ i) + b))
