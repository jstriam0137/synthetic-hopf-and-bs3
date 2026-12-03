{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorProjectivePascal where

-- The scalar Cartan convolution against the degree-one binomial row.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_; _and_)
open import Cubical.Data.Bool.Properties using (⊕-identityʳ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-suc-suc; choose₂-zero-right)

sum : ℕ → (ℕ → Bool) → Bool
sum zero f = false
sum (suc n) f = f n ⊕ sum n f

row : ℕ → ℕ → ℕ → Bool
row n i j = choose₂ 1 (i ∸ j) and choose₂ n j

private
  sum-zero : (n : ℕ) (f : ℕ → Bool) → ((j : ℕ) → j < n → f j ≡ false) → sum n f ≡ false
  sum-zero zero f h = refl
  sum-zero (suc n) f h = cong₂ _⊕_ (h n ≤-refl) (sum-zero n f (λ j less → h j (<≤-trans less ≤-sucℕ)))
  shuffle : (b j : ℕ) → suc (b + suc j) ≡ (2 + b) + j
  shuffle b j = solveℕ!
  absent : (n m j : ℕ) → j < m → row n (suc m) j ≡ false
  absent n m j (b , e) = cong (λ z → choose₂ 1 z and choose₂ n j) 
    (cong (_∸ j) (cong suc (sym e) ∙ shuffle b j) ∙ N.+∸ (2 + b) j)

formula : (n i : ℕ) → sum (suc i) (row n i) ≡ choose₂ (suc n) i
formula n zero = ⊕-identityʳ (choose₂ n 0) ∙ choose₂-zero-right n ∙ sym (choose₂-zero-right (suc n))
formula n (suc i) = cong₂ _⊕_
  (cong (λ x → choose₂ 1 x and choose₂ n (suc i)) (N.n∸n (suc i)))
  (cong₂ _⊕_ (cong (λ x → choose₂ 1 x and choose₂ n i) (N.+∸ 1 i))
    (sum-zero i (row n (suc i)) (absent n i)) ∙ ⊕-identityʳ (choose₂ n i))
  ∙ sym (choose₂-suc-suc n i)
