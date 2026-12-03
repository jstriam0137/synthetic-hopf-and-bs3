{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicWordLifts where

-- A word of global edge indices with computed gradings has a canonical
-- actual finite-rectangle monomial, whose polynomial is unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.List.Base using ([])
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Word
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts
import HopfInvariantOne.Algebra.AtomicEdgeGradings as Grade
import HopfInvariantOne.Algebra.AtomicCutFamilies as Target
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

module Construction (d k n : ℕ) (w : Word.Word n)
  (deg : S.sumWord n S.internalCost w ≡ d) (wei : S.sumWord n S.mayCost w ≡ k) where
  private
    module Box = Word.Rectangle d d
    cols = Grade.Fit.embed d n w (≤-reflexive deg)
  expanded : Box.expand n cols ≡ w
  expanded = Grade.Fit.expand d n w (≤-reflexive deg)
  checked : Target.InDegree.Checked d k n
  checked = cols , (S.At.internal d n cols ∙ cong (S.sumWord n S.internalCost) expanded ∙ deg) ,
    (S.At.may d n cols ∙ cong (S.sumWord n S.mayCost) expanded ∙ wei)
  raw : Target.InDegree.raw d k n checked ≡ Word.poly n w
  raw = Box.polynomial n cols ∙ cong (Word.poly n) expanded
  boundary-if-uncut : Cuts.cuts n w ≡ [] → Full.d n .fst (Target.InDegree.raw d k n checked) ≡ AbGroupStr.0g (Full.A (suc n) .snd)
  boundary-if-uncut no-cut = cong (Full.d n .fst) raw ∙ Cuts.boundary n w ∙ cong (Cuts.polySum (suc n)) no-cut
