{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientFold where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.BasicLaws using (projection-last)
open import HopfInvariantOne.SteenrodSource.CoefficientSequences

module Construction {ℓ} (A : Type ℓ) (plus : A → A → A)
  (term : (r j : ℕ) → EM ℤ/2 j → A) where

  fold : (r n : ℕ) → EM ℤ/2 ˣ n → A
  fold r zero a = term r 0 a
  fold r (suc n) (v , a) = plus (fold (suc r) n v) (term r (suc n) a)

  summand : (r n : ℕ) → EM ℤ/2 ˣ n → (j : ℕ) → j ≤ n → A
  summand r n v j p = term (r + fst p) j (projˣ (EM ℤ/2) n j p v)

  abstract
    fold-sum : (r n : ℕ) (v : EM ℤ/2 ˣ n)
      → fold r n v ≡ sum≤ n (summand r n v) plus
    fold-sum r zero a = cong₂ (λ d a → term d 0 a) (sym (+-zero r)) (sym (transportRefl a))
    fold-sum r (suc n) (v , a) = cong₂ plus lower-sum top
      where
      large : (j : ℕ) → j ≤ suc n → A
      large = summand r (suc n) (v , a)

      offset : (d : ℕ) → suc r + d ≡ r + (d + 1)
      offset d = sym (+-suc r d)
        ∙ cong (r +_) (sym (+-suc d 0 ∙ cong suc (+-zero d)))

      lower-sum : fold (suc r) n v ≡ sum-helper≤ (suc n) large plus n (≤-trans (1 , refl) (0 , refl))
      lower-sum = fold-sum (suc r) n v
        ∙ cong (λ f → sum≤ n f plus) (funExt λ j → funExt λ p →
            cong₂ (λ d a → term d j a) (offset (fst p)) (sym (projection-low n j p v a)))
        ∙ sum-helper≤-suc n large plus n (0 , refl)
        ∙ cong (sum-helper≤ (suc n) large plus n) (isProp≤ _ _)

      top : term r (suc n) a ≡ large (suc n) (0 , refl)
      top = cong₂ (λ d a → term d (suc n) a) (sym (+-zero r))
        (sym (projection-last (EM ℤ/2) (suc n) (0 , refl) (v , a)))

    fold-coefficient-sum : (r n : ℕ) (v : EM ℤ/2 ˣ n)
      → fold r n v
        ≡ sum≤ n (λ j p → term (r + fst p) j (coefficient n v j)) plus
    fold-coefficient-sum r n v = fold-sum r n v
      ∙ cong (λ f → sum≤ n f plus) (funExt λ j → funExt λ p →
          cong (term (r + fst p) j) (sym (coefficient-below n v j p)))
