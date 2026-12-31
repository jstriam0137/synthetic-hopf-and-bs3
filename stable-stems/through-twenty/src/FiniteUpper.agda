{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteUpper where

-- A common upper bound for any finite list of natural numbers.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; ≤SumRight)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Unit using (tt)

abstract
  large : (m : ℕ) (k : Fin m → ℕ) → Σ[ r ∈ ℕ ] ((i : Fin m) → k i ≤ r)
  large zero k = 0 , λ ()
  large (suc m) k = let n , p = large m (λ i → k (fsuc i))
    in k fzero + n , λ { (zero , tt) → ≤SumLeft ; (suc i , t) → ≤-trans (p (i , t)) ≤SumRight }
