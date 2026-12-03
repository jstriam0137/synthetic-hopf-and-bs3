{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BinomialSymmetry where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-zero; +-suc; injSuc; snotz)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; ≤ᵗ-refl; <ᵗ-trans-suc)
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_)
open import Cubical.Data.Bool.Properties using (⊕-comm)
open import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right; choose₂-suc-suc)

private
  above-zero : (n k : ℕ) → n <ᵗ k → choose₂ n k ≡ false
  above-zero zero zero p = Empty.rec p
  above-zero zero (suc k) p = refl
  above-zero (suc n) zero p = Empty.rec p
  above-zero (suc n) (suc k) p = choose₂-suc-suc n k
    ∙ cong₂ _⊕_ (above-zero n (suc k) (<ᵗ-trans-suc {n = n} {m = k} p)) (above-zero n k p)

choose₂-diagonal : (n : ℕ) → choose₂ n n ≡ true
choose₂-diagonal zero = refl
choose₂-diagonal (suc n) = choose₂-suc-suc n n
  ∙ cong₂ _⊕_ (above-zero n (suc n) (≤ᵗ-refl (suc n))) (choose₂-diagonal n)

-- Complement symmetry of the executable Pascal-row coefficients, for
-- arbitrary natural indices and with the exact sum witness displayed.
choose₂-complement : (r s t : ℕ) → s + t ≡ r → choose₂ r s ≡ choose₂ r t
choose₂-complement r zero t p = choose₂-zero-right r
  ∙ sym (choose₂-diagonal r) ∙ cong (choose₂ r) (sym p)
choose₂-complement r (suc s) zero p =
  cong (choose₂ r) (sym (+-zero (suc s)) ∙ p)
  ∙ choose₂-diagonal r ∙ sym (choose₂-zero-right r)
choose₂-complement zero (suc s) (suc t) p = Empty.rec (snotz p)
choose₂-complement (suc r) (suc s) (suc t) p = choose₂-suc-suc r s
  ∙ cong₂ _⊕_
      (choose₂-complement r (suc s) t (sym (+-suc s t) ∙ injSuc p))
      (choose₂-complement r s (suc t) (injSuc p))
  ∙ ⊕-comm (choose₂ r t) (choose₂ r (suc t))
  ∙ sym (choose₂-suc-suc r t)
