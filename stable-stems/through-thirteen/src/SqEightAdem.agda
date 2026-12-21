{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SqEightAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; typ)
open import Cubical.Data.List.Base using ([]; _∷_)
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

-- Sq⁸ Sq⁸ = Sq¹⁵ Sq¹ + Sq¹⁴ Sq² + Sq¹² Sq⁴. The finite word
-- calculation is checked by reduction of the existing Adem checker.
abstract
  sq88 : {X : Pointed ℓ-zero} (x : coHomRed 18 ℤ/2 X)
    → SqRed⁺ 18 1 x ≡ 0ₕ∙ 19
    → SqRed⁺ 18 2 x ≡ 0ₕ∙ 20
    → SqRed⁺ 18 4 x ≡ 0ₕ∙ 22
    → SqRed⁺ 26 8 (SqRed⁺ 18 8 x) ≡ 0ₕ∙ 34
  sq88 {X} x one two four = E.faithful 34 _ _
    (E.word-agrees 18 (8 ∷ 8 ∷ []) x
      ∙ sym (A.+IdR _)
      ∙ cong (C.value (8 ∷ 8 ∷ []) A.+_) (sym tail-zero)
      ∙ C.cancels 2
        ((8 ∷ 8 ∷ []) ∷ (15 ∷ 1 ∷ []) ∷ (14 ∷ 2 ∷ []) ∷ (12 ∷ 4 ∷ []) ∷ []) refl
      ∙ sym zero-image)
    where
    module E = Reduced.At X using (embed; faithful; word-agrees)
    module T = Total.Construction (typ X) using (total)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (typ X) using (action)
    module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X))
      (E.embed 18 .fst x) using (value; read; cancels)

    zero-image : E.embed 34 .fst (0ₕ∙ 34) ≡ A.0g
    zero-image = IsGroupHom.pres1 (E.embed 34 .snd)

    fifteen-one : C.value (15 ∷ 1 ∷ []) ≡ A.0g
    fifteen-one = sym (E.word-agrees 18 (15 ∷ 1 ∷ []) x)
      ∙ cong (E.embed 34 .fst) (cong (SqRed⁺ 19 15) one
        ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 19 15 .snd)) ∙ zero-image

    fourteen-two : C.value (14 ∷ 2 ∷ []) ≡ A.0g
    fourteen-two = sym (E.word-agrees 18 (14 ∷ 2 ∷ []) x)
      ∙ cong (E.embed 34 .fst) (cong (SqRed⁺ 20 14) two
        ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 20 14 .snd)) ∙ zero-image

    twelve-four : C.value (12 ∷ 4 ∷ []) ≡ A.0g
    twelve-four = sym (E.word-agrees 18 (12 ∷ 4 ∷ []) x)
      ∙ cong (E.embed 34 .fst) (cong (SqRed⁺ 22 12) four
        ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 22 12 .snd)) ∙ zero-image

    tail-zero : C.read
      ((15 ∷ 1 ∷ []) ∷ (14 ∷ 2 ∷ []) ∷ (12 ∷ 4 ∷ []) ∷ []) ≡ A.0g
    tail-zero = cong₂ A._+_ fifteen-one
      (cong₂ A._+_ fourteen-two (A.+IdR _ ∙ twelve-four) ∙ A.+IdL A.0g)
      ∙ A.+IdL A.0g
