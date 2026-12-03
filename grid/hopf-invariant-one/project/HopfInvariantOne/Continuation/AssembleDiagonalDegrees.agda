{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.AssembleDiagonalDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; zero-≤; suc-≤-suc; ≤SumLeft)
open import Cubical.Data.Sum using (inl; inr)
import HopfInvariantOne.Continuation.CanonicalDiagonalDegree as Range
import HopfInvariantOne.Continuation.FirstMixedWindow as Bounds

module At (b c w : ℕ) (fits : w ≤ b) (P : ℕ → ℕ → Type₀) where
  private module B = Bounds.Range.B b c w fits using (upper)
  all : ((d : ℕ) → d ≤ B.upper 0 → P 0 d) →
    ((n d : ℕ) → d + (n + 0) ≤ (13 + b) + c → P n d) →
    ((n d r : ℕ) → r ≤ w → n + 0 ≤ 5 → suc d + (n + 0) ≡ (7 + b) + ((7 + c) + r) → P n (suc d)) →
    (n : ℕ) → n ≤ 5 → (d : ℕ) → d ≤ B.upper n → P n d
  all base low high zero depth d bound = base d bound
  all base low high (suc n) depth zero bound = low (suc n) zero
    (subst (_≤ (13 + b) + c) (sym (+-zero (suc n))) (≤-trans depth (≤-trans
      (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))))) (≤SumLeft {n = 13 + b} {k = c}))))
  all base low high (suc n) depth (suc d) bound with Range.At.cover b c w fits (suc n) (suc d) depth bound
  ... | inl below = low (suc n) (suc d) below
  ... | inr (r , within , grade) = high (suc n) d r within (subst (_≤ 5) (sym (+-zero (suc n))) depth) grade
