{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveOddSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)

module At (X : Pointed₀) (u : coHomRed 16 ℤ/2 X) where
  private
    module E = Embed.At X using (embed; faithful; word-agrees)
    module T = Total.Construction (X .fst) using (total)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (X .fst) using (action)
    module R = Check.At.With T.total O.action (Exp.At.double-zero (X .fst)) (E.embed 16 .fst u) using (value; read; sound)
    eq : (w v : Word) → Check.normal-parity 2 (w ∷ []) ≡ Check.normal-parity 2 (v ∷ []) → R.value w ≡ R.value v
    eq w v p = sym (A.+IdR (R.value w)) ∙ sym (R.sound 2 (w ∷ [])) ∙ cong R.read p ∙ R.sound 2 (v ∷ []) ∙ A.+IdR (R.value v)
  abstract
    three : SqRed⁺ 16 3 u ≡ SqRed⁺ 18 1 (SqRed⁺ 16 2 u)
    three = E.faithful 19 _ _ (E.word-agrees 16 (3 ∷ []) u ∙ eq (3 ∷ []) (1 ∷ 2 ∷ []) refl ∙ sym (E.word-agrees 16 (1 ∷ 2 ∷ []) u))
    five : SqRed⁺ 16 5 u ≡ SqRed⁺ 20 1 (SqRed⁺ 16 4 u)
    five = E.faithful 21 _ _ (E.word-agrees 16 (5 ∷ []) u ∙ eq (5 ∷ []) (1 ∷ 4 ∷ []) refl ∙ sym (E.word-agrees 16 (1 ∷ 4 ∷ []) u))
