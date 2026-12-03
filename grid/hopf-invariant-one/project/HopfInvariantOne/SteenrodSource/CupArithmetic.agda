{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CupArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2

-- Checked computation equations for the actual cup product, made abstract
-- to avoid expanding its construction at concrete small degrees.
abstract
  mul : (n m : ℕ) → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n + m)
  mul = ⌣ₖ₂'

  mul-source : (n m : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m)
    → mul n m x y ≡ ⌣ₖ₂' n m x y
  mul-source n m x y = refl

  mul-zero-right : (n m : ℕ) (x : EM ℤ/2 n) → mul n m x (0ₖ m) ≡ 0ₖ (n + m)
  mul-zero-right = ⌣ₖ₂'-0ₖ

  mul-zero-left : (n m : ℕ) (y : EM ℤ/2 m) → mul n m (0ₖ n) y ≡ 0ₖ (n + m)
  mul-zero-left = 0ₖ-⌣ₖ₂'

  mul-distrib-left : (n m : ℕ) (x : EM ℤ/2 n) (y z : EM ℤ/2 m)
    → mul n m x (y +ₖ z) ≡ mul n m x y +ₖ mul n m x z
  mul-distrib-left = distrL⌣ₖ₂'

  mul-distrib-right : (n m : ℕ) (x y : EM ℤ/2 n) (z : EM ℤ/2 m)
    → mul n m (x +ₖ y) z ≡ mul n m x z +ₖ mul n m y z
  mul-distrib-right = distrR⌣ₖ₂'

  mul-comm : (n m : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m)
    → PathP (λ i → EM ℤ/2 (+-comm n m i)) (mul n m x y) (mul m n y x)
  mul-comm = comm⌣ₖ₂'

  mul-assoc : (n m k : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m) (z : EM ℤ/2 k)
    → PathP (λ i → EM ℤ/2 (+-assoc n m k i))
      (mul n (m + k) x (mul m k y z)) (mul (n + m) k (mul n m x y) z)
  mul-assoc = assoc⌣ₖ₂'

  degree-loop : (n : ℕ) (p : n ≡ n) (x : EM ℤ/2 n) → subst (EM ℤ/2) p x ≡ x
  degree-loop n p x = cong (λ q → subst (EM ℤ/2) q x) (isSetℕ n n p refl) ∙ transportRefl x
