{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PositiveWordOnZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as R

module At (X : Pointed₀) where
  on-zero : (n : ℕ) (w : Word) (x : coHomRed n ℤ/2 X) → x ≡ 0ₕ∙ n → R.At.reduced-word X n w x ≡ 0ₕ∙ (R.output n w)
  on-zero n [] x p = p
  on-zero n (a ∷ w) x p = cong (SqRed⁺ {A = X} (R.output n w) a) (on-zero n w x p)
    ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} (R.output n w) a .snd)
