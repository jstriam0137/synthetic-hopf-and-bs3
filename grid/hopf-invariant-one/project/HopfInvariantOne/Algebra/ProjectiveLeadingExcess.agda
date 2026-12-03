{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingExcess where

-- Number of nonunit factors in the leading projective monomial.
-- The residual raised-degree budget is twice the first square.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _∸_; inj-+m; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-∸-+-cancel)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Digits

slots : List ℕ → ℕ
slots [] = 0
slots (a ∷ as) = a + slots as

private
  budget : W.Word → ℕ
  budget w = Digits.head w + Digits.head w
  fit : ∀ a w → W.Fits a w → budget w ≤ a
  fit a [] h = zero-≤
  fit a (b ∷ w) h = h
  reorder : ∀ r s a d → (r + s) + (a + d) ≡ (r + (s + d)) + a
  reorder r s a d = solveℕ!
  remainder : ∀ a w → W.Fits a w → (a ∸ budget w) + budget w ≡ a
  remainder a w fits = ≤-∸-+-cancel (fit a w fits)

raised-budget : ∀ w → W.Admissible w → slots (Digits.to-exponents w) + W.degree w ≡ budget w
raised-budget [] ad = refl
raised-budget (a ∷ w) ad = reorder (a ∸ budget w) (slots (Digits.to-exponents w)) a (W.degree w)
  ∙ cong (_+ a) (cong ((a ∸ budget w) +_) (raised-budget w (ad .snd .snd)) ∙ remainder a w (ad .snd .fst))

support : ∀ w → W.Admissible w → slots (Digits.to-exponents w) ≡ W.excess w
support [] ad = refl
support (a ∷ w) ad = inj-+m {m = W.degree w} (sym (+-assoc (a ∸ budget w) (slots (Digits.to-exponents w)) (W.degree w))
  ∙ cong ((a ∸ budget w) +_) (raised-budget w (ad .snd .snd)) ∙ remainder a w (ad .snd .fst)
  ∙ sym (W.head-recovered a w ad))
