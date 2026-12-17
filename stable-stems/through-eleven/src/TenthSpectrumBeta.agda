{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthSpectrumBeta where

-- Read the same element of degree three at the three source
-- dimensions for the bracket. Read degree ten back on S¹².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import SpectrumCharts using (G; from-base; third)
open import SpectrumPairings using (read)
open import StableStems.Range using (module Stem)
open import StableStems.Third using (third-stem)
import MarkedNullHopf as Hopf
import BetaOne as B
import TenthMarks as Marks

module At (k : ℕ) where
  α₁ : fst (G 3 (7 + k))
  α₁ = fst (fst (third (7 + k))) (16 , tt)

  private
    e = fst (from-base 10 k)

  β₁ : fst (G 10 k)
  β₁ = fst e Marks.β₁

  Member : fst (G 10 k) → Type₀
  Member x = B.Bracket.Member (invEq e x)

  abstract
    reads : (d : ℕ) → fst (fst (read 3 (7 + k) d)) α₁ ≡ ∣ B.α₁ d ∣₂
    reads d = cong (fst (fst (Stem.stabilize 3 d)))
      (retEq (fst (from-base 3 (7 + k))) (fst (fst (third-stem 0)) (16 , tt))) ∙ B.coordinate d

    left : fst (fst (read 3 (7 + k) 7)) α₁ ≡ ∣ B.left ∣₂
    left = reads 7

    middle : fst (fst (read 3 (7 + k) 10)) α₁ ≡ ∣ B.middle ∣₂
    middle = reads 10

    right : fst (fst (read 3 (7 + k) 13)) α₁ ≡ ∣ B.right ∣₂
    right = reads 13

    member : Member β₁
    member = subst B.Bracket.Member (sym (retEq e Marks.β₁)) (snd Hopf.Beta.β₁)

    unique : (x : fst (G 10 k)) → Member x → β₁ ≡ x
    unique x p = cong (fst e) (cong fst (Hopf.Beta.unique Hopf.Beta.β₁ (invEq e x , p))) ∙ secEq e x
