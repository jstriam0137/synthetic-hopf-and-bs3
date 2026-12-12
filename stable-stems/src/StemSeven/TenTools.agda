{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TenTools where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)

module RedGroup (X : Pointed₀) (d : ℕ) where
  private
    module H = AbGroupStr (coHomRedGr d ℤ/2 X .snd)
    module T = Raw.At X using (embed; faithful)
    f = T.embed d
  abstract
    twice : (x : coHomRed d ℤ/2 X) → x H.+ x ≡ H.0g
    twice x = T.faithful d _ _ (IsGroupHom.pres· (f .snd) x x
      ∙ Exp.At.double-zero (X .fst) (f .fst x) ∙ sym (IsGroupHom.pres1 (f .snd)))

    strip : (p : d ≡ d) (x : coHomRed d ℤ/2 X) → subst (λ k → coHomRed k ℤ/2 X) p x ≡ x
    strip p x = cong (λ q → subst (λ k → coHomRed k ℤ/2 X) q x) (isSetℕ d d p refl)
      ∙ substRefl x

module Along {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) (v : coHomRed n ℤ/2 Y) where
  private
    module A = Raw.At X using (reduced-word)
    module B = Raw.At Y using (reduced-word)
    raw : (w : Words.Word) → coHomFun∙ (Raw.output n w) f (B.reduced-word n w v)
      ≡ A.reduced-word n w (coHomFun∙ n f v)
    raw [] = refl
    raw (i ∷ w) = SqRed⁺-natural (Raw.output n w) i f (B.reduced-word n w v)
      ∙ cong (SqRed⁺ (Raw.output n w) i) (raw w)

  abstract
    natural : (w : Words.Word) (d : ℕ) (p : Words.degree w ≡ d)
      → coHomFun∙ (n + d) f (Red.At.Data.word Y n w v d p)
        ≡ Red.At.Data.word X n w (coHomFun∙ n f v) d p
    natural w d p = sym (substCommSlice
      (λ k → coHomRed k ℤ/2 Y) (λ k → coHomRed k ℤ/2 X)
      (λ k → coHomFun∙ k f) shift (B.reduced-word n w v))
      ∙ cong (subst (λ k → coHomRed k ℤ/2 X) shift) (raw w)
      where
      shift : Raw.output n w ≡ n + d
      shift = Red.output-degree n w ∙ cong (n +_) p
