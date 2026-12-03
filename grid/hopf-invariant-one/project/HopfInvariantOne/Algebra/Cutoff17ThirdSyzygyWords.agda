{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cutoff17ThirdSyzygyWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.List using (List; []; _∷_; _++_; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

-- These are the coefficients on the five first-stage generators after
-- composing the degree-17 third column with the eight second columns.
-- Each word is written in order of composition, outer square first.

Entry = Word × ℕ

second : ℕ → List Entry
second 0 = ((1 ∷ []) , 0) ∷
  []
second 1 = ((2 ∷ []) , 1) ∷
  ((3 ∷ []) , 0) ∷
  []
second 2 = ((1 ∷ []) , 2) ∷
  ((2 ∷ 1 ∷ []) , 1) ∷
  ((4 ∷ []) , 0) ∷
  []
second 3 = ((4 ∷ []) , 2) ∷
  ((6 ∷ []) , 1) ∷
  ((7 ∷ []) , 0) ∷
  []
second 4 = ((1 ∷ []) , 3) ∷
  ((4 ∷ 2 ∷ 1 ∷ []) , 1) ∷
  ((6 ∷ 2 ∷ []) , 0) ∷
  ((7 ∷ []) , 1) ∷
  ((8 ∷ []) , 0) ∷
  []
second 5 = ((2 ∷ []) , 3) ∷
  ((4 ∷ 2 ∷ []) , 2) ∷
  ((7 ∷ 2 ∷ []) , 0) ∷
  ((8 ∷ []) , 1) ∷
  []
second 6 = ((8 ∷ []) , 3) ∷
  ((12 ∷ []) , 2) ∷
  ((14 ∷ []) , 1) ∷
  ((15 ∷ []) , 0) ∷
  []
second 7 = ((1 ∷ []) , 4) ∷
  ((8 ∷ 4 ∷ 2 ∷ 1 ∷ []) , 1) ∷
  ((10 ∷ 3 ∷ []) , 2) ∷
  ((10 ∷ 4 ∷ 2 ∷ []) , 0) ∷
  ((11 ∷ 4 ∷ []) , 1) ∷
  ((12 ∷ 2 ∷ 1 ∷ []) , 1) ∷
  ((13 ∷ 3 ∷ []) , 0) ∷
  ((14 ∷ 2 ∷ []) , 0) ∷
  ((15 ∷ []) , 1) ∷
  ((16 ∷ []) , 0) ∷
  []
second _ = []

third : List Entry
third = ((1 ∷ []) , 6) ∷
  ((4 ∷ 2 ∷ 1 ∷ []) , 5) ∷
  ((6 ∷ 2 ∷ []) , 4) ∷
  ((6 ∷ 3 ∷ []) , 3) ∷
  ((7 ∷ []) , 5) ∷
  ((8 ∷ []) , 4) ∷
  ((8 ∷ 3 ∷ 1 ∷ []) , 2) ∷
  ((8 ∷ 4 ∷ []) , 2) ∷
  ((9 ∷ []) , 3) ∷
  ((10 ∷ 5 ∷ []) , 0) ∷
  ((12 ∷ []) , 2) ∷
  ((15 ∷ []) , 0) ∷
  []

terms-on : ℕ → Word → List Entry → List Word
terms-on j prefix [] = []
terms-on j prefix ((w , k) ∷ xs) with discreteℕ j k
... | yes _ = (prefix ++ w) ∷ terms-on j prefix xs
... | no _ = terms-on j prefix xs

compose-column : ℕ → List Entry → List Word
compose-column j [] = []
compose-column j ((prefix , k) ∷ xs) = terms-on j prefix (second k) ++ compose-column j xs

column1 : List Word
column1 = compose-column 0 third

certificate1 : Check.normal-parity 5 column1 ≡ []
certificate1 = refl

column2 : List Word
column2 = compose-column 1 third

certificate2 : Check.normal-parity 7 column2 ≡ []
certificate2 = refl

column4 : List Word
column4 = compose-column 2 third

certificate4 : Check.normal-parity 9 column4 ≡ []
certificate4 = refl

column8 : List Word
column8 = compose-column 3 third

certificate8 : Check.normal-parity 6 column8 ≡ []
certificate8 = refl

column16 : List Word
column16 = compose-column 4 third

certificate16 : Check.normal-parity 0 column16 ≡ []
certificate16 = refl

module At {ℓ : Level} (G : AbGroup ℓ) (act : Sq.SquareAction G)
  (two : (u : G .fst) → AbGroupStr._+_ (G .snd) u u ≡ AbGroupStr.0g (G .snd)) (x : G .fst) where
  private module R = Check.At.With G act two x using (read; cancels)

  vanishes1 : R.read column1 ≡ AbGroupStr.0g (G .snd)
  vanishes1 = R.cancels 5 column1 certificate1

  vanishes2 : R.read column2 ≡ AbGroupStr.0g (G .snd)
  vanishes2 = R.cancels 7 column2 certificate2

  vanishes4 : R.read column4 ≡ AbGroupStr.0g (G .snd)
  vanishes4 = R.cancels 9 column4 certificate4

  vanishes8 : R.read column8 ≡ AbGroupStr.0g (G .snd)
  vanishes8 = R.cancels 6 column8 certificate8

  vanishes16 : R.read column16 ≡ AbGroupStr.0g (G .snd)
  vanishes16 = R.cancels 0 column16 certificate16
