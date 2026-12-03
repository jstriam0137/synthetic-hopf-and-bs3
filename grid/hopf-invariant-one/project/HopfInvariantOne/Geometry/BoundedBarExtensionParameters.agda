{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedBarExtensionParameters where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc)
import Cubical.Data.FinData.Base as F
import HopfInvariantOne.Algebra.MayTensorWeight as Weight

module Cell (s k w : ℕ) (ample : w ≤ k) (r : ℕ) (bound : r ≤ w)
  (q : Σ[ v ∈ (F.Fin (suc s) → ℕ) ] Weight.sumFin (suc s) (λ i → suc (v i)) ≡ r) where
  e = suc (q .fst F.zero)
  t = Weight.sumFin s (λ i → suc (q .fst (F.suc i)))
  fits : t ≤ w
  fits = ≤-trans (subst (t ≤_) (q .snd) ≤SumRight) bound
  stable : e < suc (k + t)
  stable = suc-≤-suc (≤-trans (subst (e ≤_) (q .snd) ≤SumLeft) (≤-trans bound (≤-trans ample ≤SumLeft)))
  shifts : (k + t) + e ≡ k + r
  shifts = sym (+-assoc k t e) ∙ cong (k +_) (+-comm t e ∙ q .snd)
