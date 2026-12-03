{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveLeadingWordParity where

-- Sum all finite Cartan histories mod two in Steenrod word order.
-- An observation isolating the leading exponent vector has value one.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; <-irrefl)
open import Cubical.Data.Bool using (Bool; false; true)
import Cubical.Data.List as List
open import Cubical.Data.Vec.Base using (replicate; head; tail)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.AdmissibleWords as W
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as P
open import HopfInvariantOne.Algebra.ProjectiveLeadingWordSupport

evaluate : ∀ {n} → W.Word → (Heights n → Bool) → Bool
evaluate List.[] f = f (replicate 0)
evaluate (a List.∷ w) f = evaluate w (λ xs → P.step a xs f)

private
  inactive : ∀ u i b → (u ≡ i → b ≡ false) → P.gate u i b ≡ false
  inactive u i b z with discreteℕ u i
  ... | yes e = z e
  ... | no ne = refl

none : ∀ {n w} (f : Heights n → Bool) → (∀ {ys} (v : History n w ys) → f ys ≡ false) → evaluate w f ≡ false
none {w = List.[]} f unused = unused initial
none {n} {a List.∷ w} f unused = none {w = w} (λ xs → P.step a xs f)
  (λ {ys} v → P.empty n _ (λ bs → inactive (cost ys bs) a _ (λ e → unused (next v bs e))))

one : ∀ {n w xs} (h : History n w xs) (f : Heights n → Bool) → f xs ≡ true →
  (∀ {ys} (v : History n w ys) → ¬ (masks v ≡ masks h) → f ys ≡ false) → evaluate w f ≡ true
one initial f chosen missed = chosen
one {n} (next {xs = xs} {w = w} {a = a} h b q) f chosen missed = one h (λ ys → P.step a ys f) same other
  where
  same : P.step a xs f ≡ true
  same = P.unique b _ (P.on (cost xs b) a _ q ∙ chosen)
    (λ c ne → inactive (cost xs c) a _ (λ eq → missed (next h c eq) (λ p → ne (List.cons-inj₁ p))))
  other : ∀ {ys} (v : History n w ys) → ¬ (masks v ≡ masks h) → P.step a ys f ≡ false
  other {ys} v ne = P.empty n _ (λ c → inactive (cost ys c) a _
    (λ eq → missed (next v c eq) (λ p → ne (List.cons-inj₂ p))))

strict-different : ∀ {n} {x y : Heights n} → Lex x y → ¬ (x ≡ y)
strict-different (smaller {a = a} h) p = <-irrefl (subst (a <_) (sym (cong head p)) h)
strict-different (later h) p = strict-different h (cong tail p)

isolated-leading : ∀ n w (ad : W.Admissible w) (fits : W.excess w ≤ n) →
  let xs = leading-word n w ad fits .fst in
  (f : Heights n → Bool) → f xs ≡ true → (∀ ys → Lex ys xs → f ys ≡ false) → evaluate w f ≡ true
isolated-leading n w ad fits f chosen discard = one h f chosen missed
  where
  result = leading-word n w ad fits
  xs = result .fst
  h = result .snd .fst
  missed : ∀ {ys} (v : History n w ys) → ¬ (masks v ≡ masks h) → f ys ≡ false
  missed {ys} v ne with result .snd .snd ys v
  ... | inl (at-top , same) = Empty.rec (ne same)
  ... | inr strict = discard ys strict
