{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareWordReading where

-- Compute any coefficient of the square of a homogeneous word.
-- Only the Adem normalization and its degree need to be checked.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open IsGroupHom

open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)

module Over (n k : ℕ) where
  module A = Window n k
  m = suc (n + k)

  abstract
    word : (w : Word) (d : output (suc n) w ≡ m) →
      A.point w ≡ subst (λ q → fst (H A.X q)) d (A.A.R.reduced-word (suc n) w A.u)
    word w d = sym (A.on-point w d)

  abstract
    reads : (w : Word) (q : output (suc n) w ≡ m) →
      fst (A.A.R.embed m) (A.point w) ≡ A.R.value w
    reads w q = cong (fst (A.A.R.embed m)) (word w q)
      ∙ sym (λ i → fst (A.A.R.embed (q i))
        (subst-filler (λ j → fst (H A.X j)) q (A.A.R.reduced-word (suc n) w A.u) i))
      ∙ A.A.R.word-agrees (suc n) w A.u

    after : (w : Word) (q : output (suc n) w ≡ m) (j : ℕ) →
      fst (A.A.R.embed (m + j)) (SqRed⁺ m j (A.point w)) ≡ A.R.value (j ∷ w)
    after w q j = cong (λ z → fst (A.A.R.embed (m + j)) (SqRed⁺ m j z)) (word w q)
      ∙ sym (λ i → fst (A.A.R.embed (q i + j))
        (SqRed⁺ (q i) j (subst-filler (λ z → fst (H A.X z)) q (A.A.R.reduced-word (suc n) w A.u) i)))
      ∙ A.A.R.word-agrees (suc n) (j ∷ w) A.u
