{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveLeadingWordRead where

-- Evaluate genuine squares with an arbitrary admissible word, in
-- outermost-square-first order. Each factor starts at x = x^(2^0).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.List.Base as List
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Vec.Base using (Vec; replicate)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex)
import HopfInvariantOne.Algebra.ProjectiveLeadingWordSupport as S
import HopfInvariantOne.Algebra.ProjectiveLeadingWordParity as Count
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as P
import HopfInvariantOne.Geometry.ProjectiveDyadicExpansion as D
import HopfInvariantOne.Geometry.ProjectiveVectorCartan as V

module At (X L : Type₀) (axis : L → X → RP.X) where
  private module A = D.At.A X L axis using (read; module Q; one-square)
  reader : A.Q.Coordinates → W.Word → A.Q.Coordinates
  reader ρ List.[] = ρ
  reader ρ (a List.∷ w) = reader (A.Q.square ρ a) w

  module On {r : ℕ} (ls : Vec L (suc r)) where
    value : A.Q.Coordinates → Heights (suc r) → Bool
    value ρ xs = A.read ρ (D.decode (V.monomial ls xs))
    single : ∀ (ρ : A.Q.Coordinates) a xs → value (A.Q.square ρ a) xs ≡ P.step a xs (value ρ)
    single ρ a xs = A.one-square ρ a (D.decode m) ∙ D.one a m (A.read ρ) ∙ sym (V.one a ls xs (λ u → A.read ρ (D.decode u)))
      where m = V.monomial ls xs
    actual : ∀ ρ w → value (reader ρ w) (replicate 0) ≡ Count.evaluate w (value ρ)
    actual ρ List.[] = refl
    actual ρ (a List.∷ w) = actual (A.Q.square ρ a) w ∙ cong (Count.evaluate w) (funExt (single ρ a))
    leading : ∀ ρ w (ad : W.Admissible w) (fits : W.excess w ≤ suc r) →
      let xs = S.leading-word (suc r) w ad fits .fst in
      value ρ xs ≡ true → (∀ ys → Lex ys xs → value ρ ys ≡ false) → value (reader ρ w) (replicate 0) ≡ true
    leading ρ w ad fits top below = actual ρ w ∙ Count.isolated-leading (suc r) w ad fits (value ρ) top below

    above : ∀ ρ w (ad : W.Admissible w) (fits : W.excess w ≤ suc r) →
      let xs = S.leading-word (suc r) w ad fits .fst in
      value ρ xs ≡ false → (∀ ys → Lex ys xs → value ρ ys ≡ false) → value (reader ρ w) (replicate 0) ≡ false
    above ρ w ad fits at-top below = actual ρ w ∙ Count.none (value ρ) all-zero
      where
      result = S.leading-word (suc r) w ad fits
      all-zero : ∀ {ys} (v : S.History (suc r) w ys) → value ρ ys ≡ false
      all-zero {ys} v with result .snd .snd ys v
      ... | inl (same , _) = cong (value ρ) same ∙ at-top
      ... | inr strict = below ys strict
