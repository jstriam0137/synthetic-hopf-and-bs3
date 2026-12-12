{-# OPTIONS --safe --cubical --guardedness #-}
module StemThree.LowSqCertificates where

-- Candidate finite Adem certificates. No stem or generation input.
open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as C
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

r2 r4 r5 c1 c2 c4 : List Word
r2 = (1 ∷ 1 ∷ []) ∷ []
r4 = (2 ∷ 2 ∷ []) ∷ (3 ∷ 1 ∷ []) ∷ []
r5 = (1 ∷ 4 ∷ []) ∷ (2 ∷ 1 ∷ 2 ∷ []) ∷ (4 ∷ 1 ∷ []) ∷ []
c1 = (1 ∷ 4 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (4 ∷ 1 ∷ []) ∷ []
c2 = (1 ∷ 2 ∷ 1 ∷ []) ∷ (2 ∷ 2 ∷ []) ∷ []
c4 = (1 ∷ 1 ∷ []) ∷ []

-- Each certificate is a small terminating computation in the already
-- checked rewriting algorithm. Fuel need not normalize arbitrary words.
cert-r2 : C.normal-parity 5 r2 ≡ []
cert-r2 = refl
cert-r4 : C.normal-parity 5 r4 ≡ []
cert-r4 = refl
cert-r5 : C.normal-parity 5 r5 ≡ []
cert-r5 = refl
cert-c1 : C.normal-parity 5 c1 ≡ []
cert-c1 = refl
cert-c2 : C.normal-parity 5 c2 ≡ []
cert-c2 = refl
cert-c4 : C.normal-parity 5 c4 ≡ []
cert-c4 = refl

module At {ℓ} (G : AbGroup ℓ) (act : Sq.SquareAction G)
  (two : (u : G .fst) → AbGroupStr._+_ (G .snd) u u ≡ AbGroupStr.0g (G .snd)) where
  module R (u : G .fst) = C.At.With G act two u
  relation2 : (u : G .fst) → R.read u r2 ≡ AbGroupStr.0g (G .snd)
  relation2 u = R.cancels u 5 r2 cert-r2
  relation4 : (u : G .fst) → R.read u r4 ≡ AbGroupStr.0g (G .snd)
  relation4 u = R.cancels u 5 r4 cert-r4
  relation5 : (u : G .fst) → R.read u r5 ≡ AbGroupStr.0g (G .snd)
  relation5 u = R.cancels u 5 r5 cert-r5
  column1 : (u : G .fst) → R.read u c1 ≡ AbGroupStr.0g (G .snd)
  column1 u = R.cancels u 5 c1 cert-c1
  column2 : (u : G .fst) → R.read u c2 ≡ AbGroupStr.0g (G .snd)
  column2 u = R.cancels u 5 c2 cert-c2
  column4 : (u : G .fst) → R.read u c4 ≡ AbGroupStr.0g (G .snd)
  column4 u = R.cancels u 5 c4 cert-c4
