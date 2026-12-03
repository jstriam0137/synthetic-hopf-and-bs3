{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BinomialParity where

-- Connect the executable Pascal-row coefficients to the existing pinned
-- library's binomial theorem in every commutative ring of characteristic 2.
-- This is a uniform theorem, not a bounded table of binomial expansions.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _∸_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (⊕-identityʳ; ⊕-comm)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.FinData using (toℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.BinomialThm
open import Cubical.Algebra.Ring.BigOps
open import HopfInvariantOne.Algebra.BooleanReflection

lookup-pascalStep : (previous : Bool) (xs : List Bool) (i : ℕ)
  → lookupBool i (pascalStep previous xs)
    ≡ lookupBool i (previous ∷ xs) ⊕ lookupBool i xs
lookup-pascalStep previous [] zero = sym (⊕-identityʳ previous)
lookup-pascalStep previous [] (suc i) = refl
lookup-pascalStep previous (x ∷ xs) zero = refl
lookup-pascalStep previous (x ∷ xs) (suc i) = lookup-pascalStep x xs i

choose₂-zero-right : (n : ℕ) → choose₂ n 0 ≡ true
choose₂-zero-right zero = refl
choose₂-zero-right (suc n) =
  lookup-pascalStep false (pascal n) zero ∙ choose₂-zero-right n

choose₂-suc-suc : (n k : ℕ)
  → choose₂ (suc n) (suc k) ≡ choose₂ n (suc k) ⊕ choose₂ n k
choose₂-suc-suc n k = lookup-pascalStep false (pascal n) (suc k)
  ∙ ⊕-comm (choose₂ n k) (choose₂ n (suc k))

module InCharacteristicTwo {ℓ : Level} (R : CommRing ℓ)
  (characteristic-two : let open CommRingStr (snd R) in 1r + 1r ≡ 0r) where

  open CommRingStr (snd R)
  open Exponentiation R
  open Sum (CommRing→Ring R)
  module B = BinomialThm R

  coefficient : Bool → R .fst
  coefficient false = 0r
  coefficient true = 1r

  coefficient-xor : (a b : Bool)
    → coefficient (a ⊕ b) ≡ coefficient a + coefficient b
  coefficient-xor false b = sym (+IdL (coefficient b))
  coefficient-xor true false = sym (+IdR 1r)
  coefficient-xor true true = sym characteristic-two

  pascal-coefficients : (n k : ℕ) → B._choose_ n k ≡ coefficient (choose₂ n k)
  pascal-coefficients n zero = sym (cong coefficient (choose₂-zero-right n))
  pascal-coefficients zero (suc k) = refl
  pascal-coefficients (suc n) (suc k) =
    cong₂ _+_ (pascal-coefficients n (suc k)) (pascal-coefficients n k)
    ∙ sym (coefficient-xor (choose₂ n (suc k)) (choose₂ n k))
    ∙ cong coefficient (sym (choose₂-suc-suc n k))

  lucas-coefficient : (a i : Index 50)
    → coefficient (lucas6 (number a) (number i))
      ≡ B._choose_ (number a) (number i)
  lucas-coefficient a i = cong coefficient (lucas6-correct a i)
    ∙ sym (pascal-coefficients (number a) (number i))

  binomial-parity : (n : ℕ) (x y : R .fst)
    → (x + y) ^ n
      ≡ ∑ {n = suc n} (λ i → coefficient (choose₂ n (toℕ i)) · x ^ toℕ i · y ^ (n ∸ toℕ i))
  binomial-parity n x y = B.BinomialThm n x y
    ∙ ∑Ext {n = suc n} (λ i → cong (λ c → c · x ^ toℕ i · y ^ (n ∸ toℕ i))
      (pascal-coefficients n (toℕ i)))
