{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveDyadicCartanSum where

-- Collapse the complete mod-two Cartan sum on a dyadic projective
-- power. In each variable only keeping or doubling can contribute.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; snotz)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤SumRight; ≤-refl; <-weaken; suc-<; suc-≤-suc; <-irrefl; zero-<suc; ¬-<-zero)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; false≢true)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.BinomialSymmetry using (choose₂-diagonal)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree-plus-one)
open import HopfInvariantOne.Algebra.SteenrodMilnorDyadicSquare using (active-index)
open import HopfInvariantOne.SteenrodSource.SecondTermLaws using (choose₂-above-zero)
open import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals using (total)

inactive : ∀ h j → (suc j ≡ twoPower h → Empty.⊥) → choose₂ (twoPower h) (suc j) ≡ false
inactive h j other = bit (choose₂ (twoPower h) (suc j)) refl
  where
  bit : (b : Bool) → choose₂ (twoPower h) (suc j) ≡ b → b ≡ false
  bit false e = refl
  bit true e = Empty.rec (other (active-index h (suc j) zero-<suc e))

module At (h : ℕ) (f : ℕ → Bool) where
  p = twoPower h
  term : ℕ → Bool
  term j = choose₂ p j and f j
  private
    off : (j : ℕ) → suc j < p → choose₂ p (suc j) ≡ false
    off j small = inactive h j (λ e → <-irrefl (subst (suc j <_) (sym e) small))
  below : ∀ n → n < p → total n term ≡ f 0
  below zero small = cong (_and f 0) (choose₂-zero-right p)
  below (suc n) small = cong (λ b → (b and f (suc n)) ⊕ total n term) (off n small) ∙ below n (suc-< small)
  private
    at : ∀ n → n ≡ p → total n term ≡ f n ⊕ f 0
    at zero q = Empty.rec (snotz (xiDegree-plus-one h ∙ sym q))
    at (suc n) q = cong₂ _⊕_ (cong (_and f (suc n)) (cong (choose₂ p) q ∙ choose₂-diagonal p)) (below n (subst (n <_) q ≤-refl))
    stable : ∀ k → total (k + p) term ≡ f p ⊕ f 0
    stable zero = at p refl
    stable (suc k) = cong (λ b → (b and f (suc (k + p))) ⊕ total (k + p) term)
      (choose₂-above-zero p (suc (k + p)) (suc-≤-suc (≤SumRight {n = p} {k = k}))) ∙ stable k
  reached : ∀ n → p ≤ n → total n term ≡ f p ⊕ f 0
  reached n (k , q) = subst (λ d → total d term ≡ f p ⊕ f 0) q (stable k)
