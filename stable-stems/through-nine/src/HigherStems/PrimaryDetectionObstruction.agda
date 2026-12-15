{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.PrimaryDetectionObstruction where

-- Primary Sq10 and Sq12 cannot detect the ninth-stem companion or its
-- eleventh-stem eta-square product on their two-cell cones. These are
-- vanishing statements for every map at the indicated spheres; they do
-- not assert vanishing of the maps or of higher cohomology operations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Support
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Bounded

private
  module At (X : Pointed₀) (x : coHomRed 13 ℤ/2 X) where
    module E = Reduced.At X using (embed; faithful; word-agrees)
    module T = Total.Construction (typ X) using (total)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (typ X) using (action)
    module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X))
      (E.embed 13 .fst x) using (value; read; cancels)

    abstract
      -- Sq10 = Sq2 Sq8 + Sq9 Sq1.
      sq10 : SqRed⁺ 13 1 x ≡ 0ₕ∙ 14 → SqRed⁺ 13 8 x ≡ 0ₕ∙ 21 →
        SqRed⁺ 13 10 x ≡ 0ₕ∙ 23
      sq10 one eight = E.faithful 23 _ _
        (E.word-agrees 13 (10 ∷ []) x
          ∙ sym (A.+IdR _)
          ∙ cong (C.value (10 ∷ []) A.+_) (sym tail-zero)
          ∙ C.cancels 2 ((10 ∷ []) ∷ (2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []) refl
          ∙ sym zero-image)
        where
        zero-image : E.embed 23 .fst (0ₕ∙ 23) ≡ A.0g
        zero-image = IsGroupHom.pres1 (E.embed 23 .snd)
        two-eight : C.value (2 ∷ 8 ∷ []) ≡ A.0g
        two-eight = sym (E.word-agrees 13 (2 ∷ 8 ∷ []) x)
          ∙ cong (E.embed 23 .fst) (cong (SqRed⁺ 21 2) eight
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 21 2 .snd)) ∙ zero-image
        nine-one : C.value (9 ∷ 1 ∷ []) ≡ A.0g
        nine-one = sym (E.word-agrees 13 (9 ∷ 1 ∷ []) x)
          ∙ cong (E.embed 23 .fst) (cong (SqRed⁺ 14 9) one
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 14 9 .snd)) ∙ zero-image
        tail-zero : C.read ((2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []) ≡ A.0g
        tail-zero = cong₂ A._+_ two-eight (A.+IdR _ ∙ nine-one) ∙ A.+IdL A.0g

      -- Sq12 = Sq4 Sq8 + Sq11 Sq1 + Sq10 Sq2.
      sq12 : SqRed⁺ 13 1 x ≡ 0ₕ∙ 14 → SqRed⁺ 13 2 x ≡ 0ₕ∙ 15 →
        SqRed⁺ 13 8 x ≡ 0ₕ∙ 21 → SqRed⁺ 13 12 x ≡ 0ₕ∙ 25
      sq12 one two eight = E.faithful 25 _ _
        (E.word-agrees 13 (12 ∷ []) x
          ∙ sym (A.+IdR _)
          ∙ cong (C.value (12 ∷ []) A.+_) (sym tail-zero)
          ∙ C.cancels 2
            ((12 ∷ []) ∷ (4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) refl
          ∙ sym zero-image)
        where
        zero-image : E.embed 25 .fst (0ₕ∙ 25) ≡ A.0g
        zero-image = IsGroupHom.pres1 (E.embed 25 .snd)
        four-eight : C.value (4 ∷ 8 ∷ []) ≡ A.0g
        four-eight = sym (E.word-agrees 13 (4 ∷ 8 ∷ []) x)
          ∙ cong (E.embed 25 .fst) (cong (SqRed⁺ 21 4) eight
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 21 4 .snd)) ∙ zero-image
        eleven-one : C.value (11 ∷ 1 ∷ []) ≡ A.0g
        eleven-one = sym (E.word-agrees 13 (11 ∷ 1 ∷ []) x)
          ∙ cong (E.embed 25 .fst) (cong (SqRed⁺ 14 11) one
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 14 11 .snd)) ∙ zero-image
        ten-two : C.value (10 ∷ 2 ∷ []) ≡ A.0g
        ten-two = sym (E.word-agrees 13 (10 ∷ 2 ∷ []) x)
          ∙ cong (E.embed 25 .fst) (cong (SqRed⁺ 15 10) two
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 15 10 .snd)) ∙ zero-image
        tail-zero : C.read
          ((4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) ≡ A.0g
        tail-zero = cong₂ A._+_ four-eight
          (cong₂ A._+_ eleven-one (A.+IdR _ ∙ ten-two) ∙ A.+IdL A.0g)
          ∙ A.+IdL A.0g

abstract
  ninth-sq10-zero : (f : S₊∙ 22 →∙ S₊∙ 13)
    (x : coHomRed 13 ℤ/2 (cofib∙ (fst f))) → SqRed⁺ 13 10 x ≡ 0ₕ∙ 23
  ninth-sq10-zero f x = At.sq10 (cofib∙ (fst f)) x
    (V.vanishes 12 (<→≢ (8 , refl)) (λ p → <→≢ (0 , refl) (sym p)) _)
    (V.vanishes 19 (<→≢ (1 , refl)) (λ p → <→≢ (7 , refl) (sym p)) _)
    where module V = Support.At 21 12 f

  eleventh-sq12-zero : (f : S₊∙ 24 →∙ S₊∙ 13)
    (x : coHomRed 13 ℤ/2 (cofib∙ (fst f))) → SqRed⁺ 13 12 x ≡ 0ₕ∙ 25
  eleventh-sq12-zero f x = At.sq12 (cofib∙ (fst f)) x
    (V.vanishes 12 (<→≢ (10 , refl)) (λ p → <→≢ (0 , refl) (sym p)) _)
    (V.vanishes 13 (<→≢ (9 , refl)) (λ p → <→≢ (1 , refl) (sym p)) _)
    (V.vanishes 19 (<→≢ (3 , refl)) (λ p → <→≢ (7 , refl) (sym p)) _)
    where module V = Support.At 23 12 f

  no-ninth-witness : (f : S₊∙ 22 →∙ S₊∙ 13) →
    ¬ Witness.Witness (cofib∙ (fst f)) 13 10 (3 , refl)
  no-ninth-witness f w = Bounded.At.detects (cofib∙ (fst f)) 13 10 (3 , refl)
    w (ninth-sq10-zero f (fst w))

  no-eleventh-witness : (f : S₊∙ 24 →∙ S₊∙ 13) →
    ¬ Witness.Witness (cofib∙ (fst f)) 13 12 (1 , refl)
  no-eleventh-witness f w = Bounded.At.detects (cofib∙ (fst f)) 13 12 (1 , refl)
    w (eleventh-sq12-zero f (fst w))
