{-# OPTIONS --safe --cubical --guardedness #-}
module PointwiseAdemNormalForm where

-- Normalize the actual path supplied by the coefficient Adem relation.
-- The support is in descending order, just as in the defining sum.
-- Thus the proof needs neither a permutation of terms nor a change
-- of parentheses. The term at j = 0 uses Sq⁰ = id.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _∸_; +-zero)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; lUnitₖ; rUnitₖ)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.SteenrodSource.AdemCoefficientWords using (coefficient-Adem)
open import HopfInvariantOne.SteenrodSource.CoefficientWords using (C; W)
open import HopfInvariantOne.SteenrodSource.SqExtended using (C-identity)
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial using (scaleₖ)
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (word-sum)

private
  E = EM ℤ/2

  include-index : Bool → ℕ → List ℕ → List ℕ
  include-index false j js = js
  include-index true j js = j ∷ js

support : ℕ → (ℕ → Bool) → List ℕ
support zero bits = []
support (suc j) bits = include-index (bits j) j (support j bits)

indices : ℕ → ℕ → List ℕ
indices a b = support (suc (half a)) (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j)))

module Evaluation (n d : ℕ) (x : E n) where
  private
    add = _+ₖ_ {G = ℤ/2} {n = d}

  term : ℕ → E d
  term zero = C n x d
  term (suc j) = W n d (suc j) x

  evaluate : List ℕ → E d
  evaluate [] = 0ₖ d
  evaluate (j ∷ []) = term j
  evaluate (j ∷ k ∷ js) = add (term j) (evaluate (k ∷ js))

  private
    abstract
      remove-identity : (j : ℕ) → W n d j x ≡ term j
      remove-identity zero = cong (λ k → C k (C n x k) d) (+-zero n)
        ∙ cong (λ y → C n y d) (C-identity n x)
      remove-identity (suc j) = refl

      insert : (b : Bool) (j : ℕ) (js : List ℕ) →
        add (scaleₖ d b (W n d j x)) (evaluate js) ≡ evaluate (include-index b j js)
      insert false j js = lUnitₖ d (evaluate js)
      insert true j [] = rUnitₖ d (W n d j x) ∙ remove-identity j
      insert true j (k ∷ js) = cong (λ y → add y (evaluate (k ∷ js))) (remove-identity j)

  abstract
    compress : (count : ℕ) (bits : ℕ → Bool) →
      word-sum n d count bits (λ j → j) x ≡ evaluate (support count bits)
    compress zero bits = refl
    compress (suc j) bits =
      cong (add (scaleₖ d (bits j) (W n d j x))) (compress j bits)
      ∙ insert (bits j) j (support j bits)

abstract
  adem : (n a b : ℕ) → a <ᵗ 2 · b → (x : E n) →
    W n (n + (a + b)) b x ≡ Evaluation.evaluate n (n + (a + b)) x (indices a b)
  adem n a b below x = coefficient-Adem n a b below x
    ∙ Evaluation.compress n (n + (a + b)) x (suc (half a))
        (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j)))
