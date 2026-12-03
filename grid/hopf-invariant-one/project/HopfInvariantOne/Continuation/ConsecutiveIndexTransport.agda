{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.ConsecutiveIndexTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Foundations.Transport using (substComposite)

module At {ℓ : Level} (A : ℕ → ℕ → Type ℓ) where
  cast : {k k′ m m′ : ℕ} → k ≡ k′ → m ≡ m′ → A k m → A k′ m′
  cast {k′ = k′} {m} a b x = subst (A k′) b (subst (λ i → A i m) a x)

  step : {k k′ m m′ v : ℕ} (a : k ≡ k′) (b : m ≡ m′) (j : v ≡ suc k)
    (a′ : v ≡ suc k′) (b′ : suc m ≡ suc m′) (x : A v (suc m)) →
    cast (cong suc a) (cong suc b) (subst (λ i → A i (suc m)) j x) ≡ cast a′ b′ x
  step {k′ = k′} {m} {m′} a b j a′ b′ x = cong (subst (A (suc k′)) (cong suc b))
    (sym (substComposite (λ i → A i (suc m)) j (cong suc a) x)) ∙
    cong₂ (λ l r → cast {m′ = suc m′} l r x) (isSetℕ _ _ (j ∙ cong suc a) a′) (isSetℕ _ _ (cong suc b) b′)

  module For {ℓ′ : Level} (R : (k m : ℕ) → A k m → A (suc k) (suc m) → Type ℓ′) where
    changes : {k k′ m m′ : ℕ} (a : k ≡ k′) (b : m ≡ m′) (x : A k m) (y : A (suc k) (suc m)) →
      R k m x y → R k′ m′ (cast a b x) (cast (cong suc a) (cong suc b) y)
    changes {k′ = k′} {m} a b x y r = transport (λ i → R k′ (b i)
      (transport-filler (cong (A k′) b) x′ i) (transport-filler (cong (A (suc k′)) (cong suc b)) y′ i))
      (transport (λ i → R (a i) m (transport-filler (λ t → A (a t) m) x i)
                           (transport-filler (λ t → A (suc (a t)) (suc m)) y i)) r)
      where
      x′ = subst (λ u → A u m) a x
      y′ = subst (λ u → A u (suc m)) (cong suc a) y
