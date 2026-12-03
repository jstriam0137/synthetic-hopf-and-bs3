{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.ComputableSlotIndices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; zero; suc; injSuc; znots; snotz; isSetℕ)
import Cubical.Data.Empty as Empty

-- This transport reduces to the identity on closed equal natural indices,
-- even when the proof of equality comes from an arithmetic composite.
cast : ∀ {ℓ} (E : ℕ → Type ℓ) (n m : ℕ) → n ≡ m → E n → E m
cast E zero zero e x = x
cast E zero (suc m) e x = Empty.rec (znots e)
cast E (suc n) zero e x = Empty.rec (snotz e)
cast E (suc n) (suc m) e x = cast (λ k → E (suc k)) n m (injSuc e) x

private
  self : ∀ {ℓ} (E : ℕ → Type ℓ) (n : ℕ) (x : E n) → cast E n n refl x ≡ x
  self E zero x = refl
  self E (suc n) x = self (λ k → E (suc k)) n x

abstract
  computes : ∀ {ℓ} (E : ℕ → Type ℓ) {n m : ℕ} (e : n ≡ m) (x : E n) → cast E n m e x ≡ subst E e x
  computes E {n} e x = J (λ m e → cast E n m e x ≡ subst E e x)
    (self E n x ∙ sym (substRefl {B = E} {x = n} x)) e
