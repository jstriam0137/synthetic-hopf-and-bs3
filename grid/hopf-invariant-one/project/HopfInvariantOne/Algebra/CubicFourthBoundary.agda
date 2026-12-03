{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CubicFourthBoundary where

-- Prefixing the ordered cubic relation by the closed h₀ gives an
-- actual homogeneous normalized primitive for the sum of the two
-- four-letter sparse cocycles.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCubicRelations as C
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorBigraded as B
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as BM
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.CubicOrderedLift as Cubic
import HopfInvariantOne.Algebra.CubicWordLifts as L
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts

private
  module R = CommRingStr (Full.C 4 .snd)
  letter : (a : ℕ) → W.Word 1
  letter a = (0 , a) , tt
  triple : (a b c : ℕ) → W.Word 3
  triple a b c = (0 , a) , (0 , b) , (0 , c) , tt
  h-word : (a : ℕ) → C.h a ≡ W.poly 1 (letter a)
  h-word a = C.h-explicit a ∙ sym (Cuts.one 0 a)
  three : (a b c : ℕ) → C.word₃ (C.h a) (C.h b) (C.h c) ≡ W.poly 3 (triple a b c)
  three a b c = cong₂ (Concat.concatenate 2 1)
    (cong₂ C.word₂ (h-word a) (h-word b) ∙ W.poly-append 1 1 (letter a) (letter b))
    (h-word c) ∙ W.poly-append 2 1 (W.append 1 1 (letter a) (letter b)) (letter c)
  four : (a b c : ℕ) → Concat.concatenateRightSuc 1 2 (C.h 0) (C.word₃ (C.h a) (C.h b) (C.h c))
    ≡ W.poly 4 ((0 , 0) , triple a b c)
  four a b c = Cuts.right-concat 2 (C.h 0) _
    ∙ cong₂ (Concat.concatenate 1 3) (h-word 0) (three a b c)
    ∙ W.poly-append 1 3 (letter 0) (triple a b c)

module Construction (n : ℕ) where
  private
    j = suc n
    k = suc j
    d₃ = 3 · CF.twoPower j
    d = d₃ + 1
    h = C.h 0
    q = C.cubic-ordered-source n
    w₁ = C.word₃ (C.h j) (C.h j) (C.h j)
    w₂ = C.word₃ (C.h n) (C.h n) (C.h k)
    target = W.poly 4 ((0 , 0) , triple j j j) R.+ W.poly 4 ((0 , 0) , triple n n k)
    private-boundary : Full.d 3 .fst (Concat.concatenate 1 2 h q) ≡ target
    private-boundary = Concat.concatenation-Leibniz 1 2 h q
      ∙ cong₂ R._+_ (cong (Concat.leftLinear 2 2 q .fst) (C.h-is-cocycle 0)
          ∙ IsGroupHom.pres1 (Concat.leftLinear 2 2 q .snd))
          (cong (Concat.rightSucLinear 1 2 h .fst) (C.cubic-ordered-boundary n)
          ∙ IsGroupHom.pres· (Concat.rightSucLinear 1 2 h .snd) w₁ w₂)
      ∙ R.+IdL _ ∙ cong₂ R._+_ (four j j j) (four n n k)
    lifted : L.Lift 3 d (Concat.concatenate 1 2 h q)
    lifted = L.cast-degree (N.+-comm 1 d₃) (L.witness
        (BM.product 1 d₃ 1 2 (H.h 0) (Cubic.Construction.explicit-source n .fst))
        (cong (Concat.concatenate 1 2 h) (Cubic.Construction.explicit-source n .snd)))
  explicit-source : B.N d 3 .fst
  explicit-source = lifted .fst
  boundary : Full.d 3 .fst (explicit-source .fst .fst) ≡ target
  boundary = cong (Full.d 3 .fst) (lifted .snd) ∙ private-boundary
