{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module UnstableInduction where

-- Extend a table of finite unstable groups one entry at a time.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred)
open import FiniteApproximations using (FiniteType)
open import FiniteUnstableGeneration using (module Sphere)

module At (n : ℕ) where
  open Sphere n public
  Form : ℕ → Type₁
  Form r = FiniteType (fst (G r))

  abstract
    add : (r : ℕ) → Inputs r → Form r → Inputs (suc r)
    add r a b s h = extend (pred-≤-pred h)
      where
      extend : suc s ≤ r → Form (suc s)
      extend (zero , p) = subst Form (sym p) b
      extend (suc k , p) = a s (k , +-suc k (suc s) ∙ p)
