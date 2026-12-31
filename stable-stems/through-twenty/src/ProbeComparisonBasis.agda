{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonBasis where

-- Small lists of homogeneous generators on the spaces involved in
-- the comparison. The hypotheses are the usual free Steenrod charts.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SteenrodCoefficient using (module Window)
open import AdamsTerms using (H)

module Named (n k : ℕ) where
  open Window n k public using (X; u; d; module Basis; module A; module R; Test; point; zero-on; unique; read; all)
  abstract
    reads : (w : Word) (x : fst (H X (suc d))) →
      fst (A.R.embed (suc d)) x ≡ R.value w → point w ≡ x
    reads w x p = cong (fst (A.project d)) (sym p) ∙ A.retract d x

module Eight where
  open Named 50 8 public
  abstract
    w521 : point (5 ∷ 2 ∷ 1 ∷ []) ≡ (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
    w521 = reads (5 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) (A.R.word-agrees 51 (5 ∷ 2 ∷ 1 ∷ []) u)
    w62 : point (6 ∷ 2 ∷ []) ≡ (SqRed⁺ 53 6 (SqRed⁺ 51 2 u))
    w62 = reads (6 ∷ 2 ∷ []) (SqRed⁺ 53 6 (SqRed⁺ 51 2 u)) (A.R.word-agrees 51 (6 ∷ 2 ∷ []) u)
    w71 : point (7 ∷ 1 ∷ []) ≡ (SqRed⁺ 52 7 (SqRed⁺ 51 1 u))
    w71 = reads (7 ∷ 1 ∷ []) (SqRed⁺ 52 7 (SqRed⁺ 51 1 u)) (A.R.word-agrees 51 (7 ∷ 1 ∷ []) u)
    w8 : point (8 ∷ []) ≡ (SqRed⁺ 51 8 u)
    w8 = reads (8 ∷ []) (SqRed⁺ 51 8 u) (A.R.word-agrees 51 (8 ∷ []) u)

module Six where
  open Named 52 6 public
  abstract
    w42 : point (4 ∷ 2 ∷ []) ≡ (SqRed⁺ 55 4 (SqRed⁺ 53 2 u))
    w42 = reads (4 ∷ 2 ∷ []) (SqRed⁺ 55 4 (SqRed⁺ 53 2 u)) (A.R.word-agrees 53 (4 ∷ 2 ∷ []) u)
    w51 : point (5 ∷ 1 ∷ []) ≡ (SqRed⁺ 54 5 (SqRed⁺ 53 1 u))
    w51 = reads (5 ∷ 1 ∷ []) (SqRed⁺ 54 5 (SqRed⁺ 53 1 u)) (A.R.word-agrees 53 (5 ∷ 1 ∷ []) u)
    w6 : point (6 ∷ []) ≡ (SqRed⁺ 53 6 u)
    w6 = reads (6 ∷ []) (SqRed⁺ 53 6 u) (A.R.word-agrees 53 (6 ∷ []) u)

module Zero where
  open Named 58 0 public
  abstract
    unit : point ([]) ≡ u
    unit = reads ([]) u (A.R.word-agrees 59 ([]) u)

module One where
  open Named 50 1 public
  abstract
    w1 : point (1 ∷ []) ≡ (SqRed⁺ 51 1 u)
    w1 = reads (1 ∷ []) (SqRed⁺ 51 1 u) (A.R.word-agrees 51 (1 ∷ []) u)

module Two where
  open Named 50 2 public
  abstract
    w2 : point (2 ∷ []) ≡ (SqRed⁺ 51 2 u)
    w2 = reads (2 ∷ []) (SqRed⁺ 51 2 u) (A.R.word-agrees 51 (2 ∷ []) u)

module Three where
  open Named 50 3 public
  abstract
    w21 : point (2 ∷ 1 ∷ []) ≡ (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))
    w21 = reads (2 ∷ 1 ∷ []) (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)) (A.R.word-agrees 51 (2 ∷ 1 ∷ []) u)
    w3 : point (3 ∷ []) ≡ (SqRed⁺ 51 3 u)
    w3 = reads (3 ∷ []) (SqRed⁺ 51 3 u) (A.R.word-agrees 51 (3 ∷ []) u)

module First where
  open Named 52 1 public
  abstract
    w1 : point (1 ∷ []) ≡ (SqRed⁺ 53 1 u)
    w1 = reads (1 ∷ []) (SqRed⁺ 53 1 u) (A.R.word-agrees 53 (1 ∷ []) u)

module Unit51 where
  open Named 50 0 public
  abstract
    unit : point ([]) ≡ u
    unit = reads ([]) u (A.R.word-agrees 51 ([]) u)

module Unit53 where
  open Named 52 0 public
  abstract
    unit : point ([]) ≡ u
    unit = reads ([]) u (A.R.word-agrees 53 ([]) u)
