{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphericalCartan where

-- Cartan for an external product with a spherical second factor.
-- We keep one simultaneous homotopy for all values of the first factor.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-sucℕ)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.CartanSquares
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)
open import SphericalPower using (K; o; high)

module At (n m r : ℕ) (b : S₊ m → K m) where
  private
    d = (n + m) + r
    term : S₊ m → K n → ℕ → K d
    term s x = cartan-term n m r x (b s)

  abstract
    high-at : (i j : ℕ) → suc (i + m) ≡ j → (f : S₊ m → K j) →
      T.∥ ((s : S₊ m) → f s ≡ o j) ∥₁
    high-at i j = J (λ j _ → (f : S₊ m → K j) → T.∥ ((s : S₊ m) → f s ≡ o j) ∥₁) (high i m)

    positive : (i : ℕ) → suc i ≤ r →
      T.∥ ((s : S₊ m) (x : K n) → term s x (suc i) ≡ o d) ∥₁
    positive i h = T.map (λ z s x →
      cartan-term-below n m r x (b s) (suc i) h
      ∙ cong (subst K e) (cong (mul a j (Sq⁺ n (r ∸ suc i) x)) (z s)
        ∙ mul-zero-right a j _)
      ∙ fromPathP (λ t → o (e t)))
      (high-at i j (sym (+-comm m (suc i))) (λ s → Sq⁺ m (suc i) (b s)))
      where
      a j : ℕ
      a = n + (r ∸ suc i)
      j = m + suc i
      e : a + j ≡ d
      e = cartan-summand-degree n m r (suc i) h

    reduce : (i : ℕ) → i ≤ r → T.∥ ((s : S₊ m) (x : K n) →
      sumBelowₖ d (suc i) (term s x) ≡ term s x 0) ∥₁
    reduce zero h = T.∣ (λ s x → rUnitₖ d _) ∣₁
    reduce (suc i) h = T.map2 (λ p q s x →
      cong₂ (_+ₖ_ {G = ℤ/2} {n = d}) (p s x) (q s x) ∙ lUnitₖ d _)
      (positive i h) (reduce i (≤-trans ≤-sucℕ h))

    cartan : T.∥ ((s : S₊ m) (x : K n) →
      Sq⁺ (n + m) r (mul n m x (b s)) ≡ term s x 0) ∥₁
    cartan = T.map (λ p s x → Sq⁺-Cartan n m r x (b s) ∙ p s x) (reduce r ≤-refl)
