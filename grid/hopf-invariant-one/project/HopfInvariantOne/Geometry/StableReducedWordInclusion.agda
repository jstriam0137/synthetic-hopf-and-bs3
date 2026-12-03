{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableReducedWordInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm; +-zero)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as R
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Ordinary
open import HopfInvariantOne.Geometry.IteratedTopSquare using (forget)

output-degree : (n : ℕ) (w : W.Word) → R.output n w ≡ n + W.degree w
output-degree n [] = sym (+-zero n)
output-degree n (a ∷ w) = cong (_+ a) (output-degree n w) ∙ sym (+-assoc n (W.degree w) a)
  ∙ cong (n +_) (+-comm (W.degree w) a)

module At (X : Pointed₀) where
  module Red = R.At X using (embed; reduced-word; word-agrees)
  module O = Ordinary.Construction (X .fst) using (inclusion; word-inclusion; homogeneous-word)
  module Data (n : ℕ) (w : W.Word) (x : coHomRed n ℤ/2 X) where
    word : (d : ℕ) → W.degree w ≡ d → coHomRed (n + d) ℤ/2 X
    word d p = subst (λ t → coHomRed t ℤ/2 X) (output-degree n w ∙ cong (n +_) p) (Red.reduced-word n w x)
    actual : (d : ℕ) (p : W.degree w ≡ d) → Red.embed (n + d) .fst (word d p)
      ≡ O.inclusion (O.homogeneous-word w (n , forget X n x))
    actual d p = sym (λ i → Red.embed (eq i) .fst (subst-filler (λ t → coHomRed t ℤ/2 X) eq (Red.reduced-word n w x) i))
      ∙ Red.word-agrees n w x ∙ O.word-inclusion w (n , forget X n x)
      where eq = output-degree n w ∙ cong (n +_) p
