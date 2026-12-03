{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemFromMaster where

-- Pure finite-sum extraction: the special-degree coefficient identity of
-- the total-power master theorem implies the conventional Adem formula.
-- The coefficient identity is the explicit input to this lemma; its
-- geometric construction is kept in the Steenrod source layer.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _^_; _∸_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order.Inductive using
  (_<ᵗ_; _≤ᵗ_; ≤ᵗ-refl; ≤ᵗ-trans; <ᵗ-trans-suc)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.AdemBinomial
import HopfInvariantOne.Algebra.LucasParity as Lucas
import HopfInvariantOne.Algebra.PrimaryAdem as Primary

private
  ≤<trans : {a b c : ℕ} → a ≤ᵗ b → b <ᵗ c → a <ᵗ c
  ≤<trans {a} {b} {c} p q = ≤ᵗ-trans {k = suc a} {m = suc b} {n = c} p q

module Construction {ℓ} (G : AbGroup ℓ) where
  open AbGroupStr (G .snd) renaming (_+_ to _+G_)
  open Primary.Additive G

  sum-cong-bounded : (n : ℕ) (f g : ℕ → G .fst)
    → ((j : ℕ) → j <ᵗ n → f j ≡ g j) → sumBelow n f ≡ sumBelow n g
  sum-cong-bounded zero f g pointwise = refl
  sum-cong-bounded (suc n) f g pointwise = cong₂ _+G_
    (pointwise n (≤ᵗ-refl n))
    (sum-cong-bounded n f g (λ j bound → pointwise j (<ᵗ-trans-suc {n = j} {m = n} bound)))

  leftTerms : (a b k : ℕ) (word : ℕ → ℕ → G .fst) → ℕ → G .fst
  leftTerms a b k word ell = scale (choose₂ ((special-degree b k ∸ b) ∸ ell) ell)
    (word (a ∸ ell) (b + ell))

  rightTerms : (a b k : ℕ) (word : ℕ → ℕ → G .fst) → ℕ → G .fst
  rightTerms a b k word j = scale (choose₂ (special-degree b k ∸ j) (a ∸ (2 · j)))
    (word ((a + b) ∸ j) j)

  ademTerms : (a b : ℕ) (word : ℕ → ℕ → G .fst) → ℕ → G .fst
  ademTerms a b word j = scale (choose₂ (b ∸ suc j) (a ∸ (2 · j)))
    (word ((a + b) ∸ j) j)

  MasterCoefficient : (a b k : ℕ) (word : ℕ → ℕ → G .fst) → Type ℓ
  MasterCoefficient a b k word = sumBelow (suc a) (leftTerms a b k word)
    ≡ sumBelow (suc (half a)) (rightTerms a b k word)

  left-reduces : (a b k : ℕ) → a <ᵗ 2 ^ k → (word : ℕ → ℕ → G .fst)
    → sumBelow (suc a) (leftTerms a b k word) ≡ word a b
  left-reduces a b k below word = sum-only-zero-index a (leftTerms a b k word)
    (λ ell positive bound → cong (λ c → scale c (word (a ∸ ell) (b + ell)))
      (special-left-coefficient b k ell positive
        (≤<trans {a = ell} {b = a} {c = 2 ^ k} bound below)))
    ∙ cong (λ c → scale c (word a (b + 0))) (choose₂-zero-right (special-degree b k ∸ b))
    ∙ cong (word a) (Nat.+-zero b)

  right-reduces : (a b k : ℕ) → a <ᵗ 2 · b → a <ᵗ 2 ^ k
    → (word : ℕ → ℕ → G .fst)
    → sumBelow (suc (half a)) (rightTerms a b k word)
      ≡ sumBelow (suc (half a)) (ademTerms a b word)
  right-reduces a b k admissibility below word =
    sum-cong-bounded (suc (half a)) (rightTerms a b k word) (ademTerms a b word)
      (λ j bound → cong (λ c → scale c (word ((a + b) ∸ j) j))
        (special-right-coefficient a b k j below
          (≤<trans {a = j} {b = half a} {c = b} bound
            (Lucas.half-less-double a b
              (subst (a <ᵗ_) (sym (Lucas.double-is-two-times b)) admissibility)))))

  adem-from-master : (a b k : ℕ) → a <ᵗ 2 · b → a <ᵗ 2 ^ k
    → (word : ℕ → ℕ → G .fst) → MasterCoefficient a b k word
    → word a b ≡ sumBelow (suc (half a)) (ademTerms a b word)
  adem-from-master a b k admissibility below word master =
    sym (left-reduces a b k below word) ∙ master ∙ right-reduces a b k admissibility below word
