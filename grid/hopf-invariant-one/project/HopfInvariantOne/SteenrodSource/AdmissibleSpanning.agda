{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.SteenrodSource.AdmissibleSpanning where

-- Concrete universal-space specialization.  The operations are the synthetic
-- squares on the direct sum of the actual cohomology groups, and the proof
-- of the conventional Adem relation is TotalAdem's constructed action.
open import Cubical.Foundations.Prelude
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.AdemRewriting
import HopfInvariantOne.Algebra.AdemRewritingSoundness as Sound
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Actual

module Construction {ℓ} (A : Type ℓ) where
  module T = Total.Construction A
  module Act = Actual.Construction A
  module W = Sound.Construction T.total Act.action
  open W public using (evaluate; linear-sum; rewrite-law; reduction-sound; spanning)

  evaluate-empty : (x : T.total .fst) → evaluate [] x ≡ x
  evaluate-empty x = refl

  evaluate-cons : ∀ a w x → evaluate (a ∷ w) x ≡ T.Sq a .fst (evaluate w x)
  evaluate-cons a w x = refl

  admissible-spanning : (w : Word) (x : T.total .fst) → evaluate w x
    ≡ linear-sum (admissible-expansion w) (λ t → evaluate (t .fst) x)
  admissible-spanning = spanning
