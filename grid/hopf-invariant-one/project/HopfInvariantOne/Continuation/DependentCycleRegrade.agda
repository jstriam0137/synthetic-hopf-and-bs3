{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.DependentCycleRegrade where

open import Cubical.Foundations.Prelude

module Along {ℓ ℓ' ℓ''} {A : Type ℓ} (C : A → Type ℓ') (L : (n : A) → C n → Type ℓ'')
  {d e : A} (q : d ≡ e) (x : C d) (σ : L d x) where
  aligned : C e
  aligned = subst C q x
  private
    path : PathP (λ i → C (q i)) x aligned
    path = subst-filler C q x
  moved : L e aligned
  moved = transport (λ i → L (q i) (path i)) σ
  track : PathP (λ i → L (q i) (path i)) σ moved
  track = transport-filler (λ i → L (q i) (path i)) σ
  preserve : ∀ {ℓ₀} (P : (n : A) (c : C n) → L n c → Type ℓ₀) →
    P d x σ → P e aligned moved
  preserve P = transport (λ i → P (q i) (path i) (track i))
