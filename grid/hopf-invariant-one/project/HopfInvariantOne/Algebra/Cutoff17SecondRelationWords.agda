{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cutoff17SecondRelationWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.List using (List; []; _∷_; _++_; map)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.Cutoff17ThirdSyzygyWords as Matrix
import HopfInvariantOne.Algebra.AdemWordCancellation as Test
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

-- Compose each of the eight relation columns with the actual first
-- polynomials in Sq¹, Sq², Sq⁴, Sq⁸ and Sq¹⁶.
compose-first : ℕ → List Word
compose-first j = map (λ e → (e .fst) ++ ((2 ^ (e .snd)) ∷ [])) (Matrix.second j)

cert0 : Test.normal-parity 1 (compose-first 0) ≡ []
cert0 = refl

cert1 : Test.normal-parity 1 (compose-first 1) ≡ []
cert1 = refl

cert2 : Test.normal-parity 4 (compose-first 2) ≡ []
cert2 = refl

cert3 : Test.normal-parity 1 (compose-first 3) ≡ []
cert3 = refl

cert4 : Test.normal-parity 6 (compose-first 4) ≡ []
cert4 = refl

cert5 : Test.normal-parity 4 (compose-first 5) ≡ []
cert5 = refl

cert6 : Test.normal-parity 1 (compose-first 6) ≡ []
cert6 = refl

cert7 : Test.normal-parity 8 (compose-first 7) ≡ []
cert7 = refl

module At {ℓ} (G : AbGroup ℓ) (act : Sq.SquareAction G)
  (two : (u : G .fst) → AbGroupStr._+_ (G .snd) u u ≡ AbGroupStr.0g (G .snd)) (x : G .fst) where
  private module R = Test.At.With G act two x using (read; cancels)

  relation2 : R.read (compose-first 0) ≡ AbGroupStr.0g (G .snd)
  relation2 = R.cancels 1 (compose-first 0) cert0

  relation4 : R.read (compose-first 1) ≡ AbGroupStr.0g (G .snd)
  relation4 = R.cancels 1 (compose-first 1) cert1

  relation5 : R.read (compose-first 2) ≡ AbGroupStr.0g (G .snd)
  relation5 = R.cancels 4 (compose-first 2) cert2

  relation8 : R.read (compose-first 3) ≡ AbGroupStr.0g (G .snd)
  relation8 = R.cancels 1 (compose-first 3) cert3

  relation9 : R.read (compose-first 4) ≡ AbGroupStr.0g (G .snd)
  relation9 = R.cancels 6 (compose-first 4) cert4

  relation10 : R.read (compose-first 5) ≡ AbGroupStr.0g (G .snd)
  relation10 = R.cancels 4 (compose-first 5) cert5

  relation16 : R.read (compose-first 6) ≡ AbGroupStr.0g (G .snd)
  relation16 = R.cancels 1 (compose-first 6) cert6

  relation17 : R.read (compose-first 7) ≡ AbGroupStr.0g (G .snd)
  relation17 = R.cancels 8 (compose-first 7) cert7
