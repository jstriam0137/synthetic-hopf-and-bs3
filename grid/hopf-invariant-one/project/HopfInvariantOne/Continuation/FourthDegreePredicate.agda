{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.FourthDegreePredicate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; injSuc; isSetℕ)

module At (H : ℕ → Type₀) (P : (k : ℕ) → H (4 + k) → Type₀) where
  abstract
    change : {n k : ℕ} (e : 4 + n ≡ 4 + k) (v : H (4 + n)) →
      P n v → P k (subst H e v)
    change {n} {k} e v c = subst (P k)
      (cong (λ path → subst H path v) (isSetℕ _ _ (cong (4 +_) p) e))
      (transport (λ i → P (p i) (subst-filler (λ j → H (4 + j)) p v i)) c)
      where
      p : n ≡ k
      p = injSuc (injSuc (injSuc (injSuc e)))
