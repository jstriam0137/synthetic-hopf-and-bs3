{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CanonicalOverlapBound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-cancelʳ; ≤-+ˡ)
open import Cubical.Tactics.NatSolver using (solveℕ!)

private
  left-count : (b c w i j v z : ℕ) →
    (v + b) + suc (suc (z + c) + w) + (i + j) ≡ ((2 + b) + c) + ((v + i) + (z + j)) + w
  left-count b c w i j v z = solveℕ!

level : (b c w n i j v z d r : ℕ) → r ≤ w →
  v + suc i ≡ 6 → z + suc (n + j) ≡ 6 →
  suc d + (suc n + (i + j)) ≡ (7 + b) + ((7 + c) + r) →
  d ≤ (v + b) + suc (suc (z + c) + w)
level b c w n i j v z d r fits a e grade = ≤-+-cancelʳ {k = suc i + suc (n + j)}
  (subst2 _≤_ (sym bound₀) (sym bound₁) (≤-+ˡ {k = ((2 + b) + c) + (6 + 6)} fits))
  where
  arm : d + (suc i + suc (n + j)) ≡ suc d + (suc n + (i + j))
  arm = solveℕ!
  regrade : (7 + b) + ((7 + c) + r) ≡ ((2 + b) + c) + (6 + 6) + r
  regrade = solveℕ!
  bound₀ = arm ∙ grade ∙ regrade
  bound₁ = left-count b c w (suc i) (suc (n + j)) v z ∙ cong₂
    (λ x y → ((2 + b) + c) + (x + y) + w) a e
