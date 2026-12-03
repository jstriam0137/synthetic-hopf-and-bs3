{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CobarFourProductWord where

-- The existing ordered four-fold product is represented by the
-- literal polynomial word in the same normalized homogeneous complex.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as G
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Product
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts

module Construction (a b c e : ℕ) where
  private
    t = MP.twoPower
    letter : ℕ → W.Word 1
    letter i = (0 , i) , tt
    ab = W.append 1 1 (letter a) (letter b)
    abc = W.append 2 1 ab (letter c)
    z₂ = Product.Construction.cycleProduct (t a) (t b) 0 0 (G.cycle a) (G.cycle b)
    z₃ = Product.Construction.cycleProduct (t a + t b) (t c) 1 0 z₂ (G.cycle c)
    raw₂ : z₂ .fst .fst .fst ≡ W.poly 2 ab
    raw₂ = cong₂ (Concat.concatenate 1 1) (sym (Cuts.one 0 a)) (sym (Cuts.one 0 b))
      ∙ W.poly-append 1 1 (letter a) (letter b)
    raw₃ : z₃ .fst .fst .fst ≡ W.poly 3 abc
    raw₃ = cong₂ (Concat.concatenate 2 1) raw₂ (sym (Cuts.one 0 c))
      ∙ W.poly-append 2 1 ab (letter c)
  degree = ((t a + t b) + t c) + t e
  cycle : BG.Cohomology.Cycles degree 3 .fst
  cycle = Product.Construction.cycleProduct ((t a + t b) + t c) (t e) 2 0 z₃ (G.cycle e)
  raw : cycle .fst .fst .fst ≡ W.poly 4 ((0 , a) , (0 , b) , (0 , c) , (0 , e) , tt)
  raw = cong₂ (Concat.concatenate 3 1) raw₃ (sym (Cuts.one 0 e))
    ∙ W.poly-append 3 1 abc (letter e)
  class-computes : BG.Cohomology.class degree 3 cycle ≡ Named.word₄ a b c e
  class-computes = refl
