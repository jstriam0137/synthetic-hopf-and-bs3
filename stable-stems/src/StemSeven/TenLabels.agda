{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TenLabels where

-- A choice of six representatives for the six admissible words in
-- degree ten. The extension to other words is irrelevant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as Words
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Raw
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import StemSeven.HighObservationExpressions as W
import StemSeven.HighFirstStage as First
import StemSeven.ExtraRelations as R
import StemSeven.ExtraCycles as Cycles
import StemSeven.ExtraClosure as Close
import StemSeven.TenTools as Tools

module I = First.I
K = EM∙ ℤ/2 20
fundamental : coHomRed 20 ℤ/2 K
fundamental = ST.∣ idfun∙ K ∣₂
read : I.C.Cofiber →∙ K
read = I.coordinate ∘∙ I.S.layer-evaluation
Label = BasisWord 10
word : Label → coHomRed 30 ℤ/2 I.C.Cofiber
word i = coHomFun∙ 30 read (Red.At.Data.word K 20 (i .fst) fundamental 10 (i .snd .snd))

private
  module A = Tools.Along read 20 fundamental
  module E = Close.At I.C.Cofiber First.u using (word73; word10)
  strip = Tools.RedGroup.strip I.C.Cofiber 30
  abstract
    compute : (w : Words.Word) (a : Words.Admissible w) (p : Words.degree w ≡ 10)
      → word (w , a , p) ≡ Red.At.Data.word I.C.Cofiber 20 w First.u 10 p
    compute w a p = A.natural w 10 p
      ∙ cong (λ x → Red.At.Data.word I.C.Cofiber 20 w x 10 p)
        (cong ST.∣_∣₂ (∘∙-idʳ read))

i631 : Label
i631 = (6 ∷ 3 ∷ 1 ∷ []) , ((5 , refl) , (0 , refl) , ((2 , refl) , (1 , refl) , ((0 , refl) , tt , tt))) , refl
i721 : Label
i721 = (7 ∷ 2 ∷ 1 ∷ []) , ((6 , refl) , (3 , refl) , ((1 , refl) , (0 , refl) , ((0 , refl) , tt , tt))) , refl
i73 : Label
i73 = (7 ∷ 3 ∷ []) , ((6 , refl) , (1 , refl) , ((2 , refl) , tt , tt)) , refl
i82 : Label
i82 = (8 ∷ 2 ∷ []) , ((7 , refl) , (4 , refl) , ((1 , refl) , tt , tt)) , refl
i91 : Label
i91 = (9 ∷ 1 ∷ []) , ((8 , refl) , (7 , refl) , ((0 , refl) , tt , tt)) , refl
i10 : Label
i10 = (10 ∷ []) , ((9 , refl) , tt , tt) , refl

representative : Words.Word → W.E.Term 29
representative (6 ∷ 3 ∷ 1 ∷ []) = R.l631
representative (7 ∷ 2 ∷ 1 ∷ []) = R.l721
representative (7 ∷ 3 ∷ []) = R.l73
representative (8 ∷ 2 ∷ []) = R.l82
representative (9 ∷ 1 ∷ []) = R.l91
representative _ = R.l10

module At (r : First.Stage.R.RealizationData) where
  module C = Cycles.At r using (value; module F; module D)
  module D = LC.Differential C.F.S.projection I.S.projection ℤ/2 29 using (differential)
  column : Label → coHomRed 29 ℤ/2 C.F.C.Cofiber
  column i = C.value (representative (i .fst))

  abstract
    d631 : D.differential .fst (C.value R.l631) ≡ word i631
    d631 = C.D.differential-on-expression R.l631
      ∙ sym (compute (i631 .fst) (i631 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i631 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i631 .fst) First.u))
    d721 : D.differential .fst (C.value R.l721) ≡ word i721
    d721 = C.D.differential-on-expression R.l721
      ∙ sym (compute (i721 .fst) (i721 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i721 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i721 .fst) First.u))
    d73 : D.differential .fst (C.value R.l73) ≡ word i73
    d73 = C.D.differential-on-expression R.l73
      ∙ E.word73
      ∙ sym (compute (i73 .fst) (i73 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i73 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i73 .fst) First.u))
    d82 : D.differential .fst (C.value R.l82) ≡ word i82
    d82 = C.D.differential-on-expression R.l82
      ∙ sym (compute (i82 .fst) (i82 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i82 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i82 .fst) First.u))
    d91 : D.differential .fst (C.value R.l91) ≡ word i91
    d91 = C.D.differential-on-expression R.l91
      ∙ sym (compute (i91 .fst) (i91 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i91 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i91 .fst) First.u))
    d10 : D.differential .fst (C.value R.l10) ≡ word i10
    d10 = C.D.differential-on-expression R.l10
      ∙ E.word10
      ∙ sym (compute (i10 .fst) (i10 .snd .fst) refl
        ∙ strip (Red.output-degree 20 (i10 .fst) ∙ cong (20 +_) refl)
          (Raw.At.reduced-word I.C.Cofiber 20 (i10 .fst) First.u))
