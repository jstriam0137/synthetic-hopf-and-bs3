{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingWordSupport where

-- Every history in the repeated projective Cartan expansion either
-- uses the displayed masks or ends strictly below their dyadic vector.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Vec.Base using (replicate)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep
open import HopfInvariantOne.Algebra.ProjectiveLeadingPrefix
open import HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan

data History (n : ℕ) : W.Word → Heights n → Type₀ where
  initial : History n [] (replicate 0)
  next : ∀ {xs w a} → History n w xs → (b : Choices n) → cost xs b ≡ a → History n (a ∷ w) (apply xs b)

masks : ∀ {n w xs} → History n w xs → List (Choices n)
masks initial = []
masks (next h b p) = b ∷ masks h

canonical : ∀ {n w xs} → Plan n w xs → History n w xs
canonical start = initial
canonical (square past e) = next (canonical past) (Extension.choice e) (Extension.square-degree e)

comparison : ∀ {n w xs ys} (candidate : Plan n w xs) (h : History n w ys) →
  ((ys ≡ xs) × (masks h ≡ masks (canonical candidate))) ⊎ Lex ys xs
comparison start initial = inl (refl , refl)
comparison (square {xs = xs} past e) (next {xs = ys} h b p) with comparison past h
... | inr strict = inr (inferior (Extension.prefix e) strict b)
... | inl (same , previous) with same-predecessor (Extension.prefix e) b
  (cong (λ v → cost v b) (sym same) ∙ p ∙ sym (Extension.square-degree e))
...   | inl equal-mask = inl (cong₂ apply same equal-mask , cong₂ _∷_ equal-mask previous)
...   | inr strict = inr (subst (λ v → Lex (apply v b) (apply xs (Extension.choice e))) (sym same) strict)

leading-word : (n : ℕ) (w : W.Word) → W.Admissible w → W.excess w ≤ n →
  Σ[ xs ∈ Heights n ] Σ[ h ∈ History n w xs ] ((ys : Heights n) (v : History n w ys) →
    ((ys ≡ xs) × (masks v ≡ masks h)) ⊎ Lex ys xs)
leading-word n w ad fits = xs , canonical plan , λ ys v → comparison plan v
  where
  result = admissible n w ad fits
  xs = result .fst
  plan = result .snd .fst
