{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleCobarPageProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.FinSet.Base using (card)
open import Cubical.Data.Sum.Base using (inl; inr)
import HopfInvariantOne.Serre.AdmissibleCobarDiagonalRows as Diagonal
import HopfInvariantOne.Serre.AdmissibleCobarRowBudget as Budget
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite
import HopfInvariantOne.Algebra.FiniteDiagonalCardinality as Numbers

private
  complete-rows : (m d : ℕ) (size exponent : ℕ → ℕ) (normal : ℕ → ℕ → ℕ)
    → size 0 ≡ 1 → (∀ j → d < j → size j ≡ 1)
    → (∀ q t → suc q + t ≡ d → normal q t ≡ 2 ^ exponent (suc q))
    → (∀ q t → suc q < m → suc q + t ≡ d → size (suc q) ≤ normal q t)
    → ∀ j → j < m → size j ≤ 2 ^ exponent j
  complete-rows m d sz ex norm vertex vacant positive rows zero p =
    subst (_≤ 2 ^ ex 0) (sym vertex) (0<^ {m = 1} (ex 0))
  complete-rows m d sz ex norm vertex vacant positive rows (suc q) p with splitℕ-≤ (suc q) d
  ... | inr negative = subst (_≤ 2 ^ ex (suc q)) (sym (vacant (suc q) negative)) (0<^ {m = 1} (ex (suc q)))
  ... | inl (t , eq) = subst (sz (suc q) ≤_) (positive q t same) (rows q t p same)
    where same = +-comm (suc q) t ∙ eq

module At (k D d : ℕ) (inside : d ≤ suc D) where
  module A = Diagonal.At k D d inside using (module R; total)
  module N = Budget.At k D d inside using (normalized-size; positive)
  module From (m : ℕ) (size : ℕ → ℕ) (vertex : size 0 ≡ 1) (vacant : ∀ j → d < j → size j ≡ 1) where
    PerRow : Type₀
    PerRow = (q t : ℕ) → suc q < m → suc q + t ≡ d → size (suc q) ≤ N.normalized-size q t

    budget : PerRow → Numbers.product size 0 m ≤ 2 ^ Finite.At.rank (2 + k) d zero-<suc
    budget input = A.total size m (complete-rows m d size (λ j → card (A.R.Row j))
      N.normalized-size vertex vacant N.positive input)
