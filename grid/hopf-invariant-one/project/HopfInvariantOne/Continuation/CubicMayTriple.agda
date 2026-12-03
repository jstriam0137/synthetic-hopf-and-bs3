{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.CubicMayTriple where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BinaryEdgeDegrees as Edge
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.AtomicPermanentCycles as Permanent
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layer
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Grade
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts
import HopfInvariantOne.Algebra.MilnorCubicRelations as C
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat

word : (a b c : ℕ) → W.Word 3
word a b c = (0 , a) , (0 , b) , (0 , c) , tt

module At (d a b c : ℕ) (fits : CF.twoPower a + (CF.twoPower b + CF.twoPower c) ≡ d) where
  private
    w = word a b c
    degree = cong₂ _+_ (Edge.power-edge a)
      (cong₂ _+_ (Edge.power-edge b) (N.+-zero _ ∙ Edge.power-edge c)) ∙ fits
    module T = Lift.Construction d 3 3 w degree refl
    module O = Ordered.Construction d 2 2
    module F = Layer.InDegree d
    module P = Permanent.Construction d 2 2 T.checked (T.boundary-if-uncut refl)
  filtered : F.K.Cycles 3 .fst
  filtered = P.filtered , kerGroup≡ (F.F.discard 3 4) (P.cycle .snd)
  index = O.numeric T.checked
  leads : Tri.Construction.equivalence d 2 2 .fst .fst (Tri.Construction.Basis.basis d 2 2 index .fst true)
    ≡ F.leading 3 .fst filtered
  leads = O.on-ordered T.checked ∙ cong (F.A.Cohomology.class 3 2) (F.A.Cohomology.cycle≡ 3 2 refl)
  score : Grade.sumCounts (d · d) (λ i → W.Rectangle.coordinates d d i .snd) (index .fst) ≡ a + (b + c)
  score = Grade.counts-word (d · d) 3 (λ i → W.Rectangle.coordinates d d i .snd) (T.checked .fst)
    ∙ S.At.cost-expand d 3 snd (T.checked .fst) ∙ cong (S.sumWord 3 snd) T.expanded
    ∙ cong (λ z → a + (b + z)) (N.+-zero c)
  raw : filtered .fst .fst .fst .fst ≡ C.word₃ (C.h a) (C.h b) (C.h c)
  raw = T.raw ∙ sym (cong₂ (Concat.concatenate 2 1)
      (cong₂ C.word₂ (edge a) (edge b) ∙ W.poly-append 1 1 (letter a) (letter b)) (edge c)
        ∙ W.poly-append 2 1 (W.append 1 1 (letter a) (letter b)) (letter c))
    where
    letter : ℕ → W.Word 1
    letter t = (0 , t) , tt
    edge : (i : ℕ) → C.h i ≡ W.poly 1 (letter i)
    edge i = C.h-explicit i ∙ sym (Cuts.one 0 i)
