{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.PairingGradeTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)

module At {ℓ ℓ′ ℓ″ : Level} (A : ℕ → Type ℓ) (X : ℕ → Type ℓ′) (V : Type ℓ″)
  (pair : (n : ℕ) → A n → X n → V) where
  natural : ∀ {i j} (q : i ≡ j) (v : A i) (x : X j) →
    pair j (subst A q v) x ≡ pair i v (subst X (sym q) x)
  natural {i} = J (λ j q → (v : A i) (x : X j) →
      pair j (subst A q v) x ≡ pair i v (subst X (sym q) x))
    (λ v x → cong (λ z → pair i z x) (substRefl {B = A} v)
      ∙ cong (pair i v) (sym (substRefl {B = X} x)))
