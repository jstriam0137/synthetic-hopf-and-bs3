{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.RightCapReindex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; isPropDec)

-- A degree-d operation with a fixed right weight j has a unique left
-- weight exactly when j ≤ d. This extends a homogeneous family by zero.
module At (j : ℕ) {ℓ : Level} (P : ℕ → Type ℓ)
  (above : (i : ℕ) → P (i + j)) (below : (d : ℕ) → ¬ j ≤ d → P d) where
  private
    choose : (d : ℕ) → Dec (j ≤ d) → P d
    choose d (yes (i , t)) = subst P t (above i)
    choose d (no small) = below d small
  all : (d : ℕ) → P d
  all d = choose d (≤Dec j d)
  selected : (i : ℕ) → all (i + j) ≡ above i
  selected i = cong (choose (i + j)) (isPropDec isProp≤ (≤Dec j (i + j)) (yes (i , refl)))
    ∙ substRefl {B = P} (above i)
  misses : (d : ℕ) (small : ¬ j ≤ d) → all d ≡ below d small
  misses d small = cong (choose d) (isPropDec isProp≤ (≤Dec j d) (no small))
