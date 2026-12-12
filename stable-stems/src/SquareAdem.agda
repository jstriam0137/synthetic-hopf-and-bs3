{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareAdem where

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

-- Sq⁴ Sq⁴ = Sq⁷ Sq¹ + Sq⁶ Sq². Check the three words in total
-- cohomology and reflect their consequence back into degree 16.
abstract
  sq44 : {X : Pointed ℓ-zero} (x : coHomRed 8 ℤ/2 X)
    → SqRed⁺ 8 1 x ≡ 0ₕ∙ 9
    → SqRed⁺ 8 2 x ≡ 0ₕ∙ 10
    → SqRed⁺ 12 4 (SqRed⁺ 8 4 x) ≡ 0ₕ∙ 16
  sq44 {X} x one two = E.faithful 16 _ _
    (E.word-agrees 8 (4 ∷ 4 ∷ []) x
      ∙ sym (A.+IdR _)
      ∙ cong (C.value (4 ∷ 4 ∷ []) A.+_) (sym tail-zero)
      ∙ C.cancels 2 ((4 ∷ 4 ∷ []) ∷ (7 ∷ 1 ∷ []) ∷ (6 ∷ 2 ∷ []) ∷ []) refl
      ∙ sym zero-image)
    where
    module E = Reduced.At X using (embed; faithful; word-agrees)
    module T = Total.Construction (typ X) using (total)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (typ X) using (action)
    module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X))
      (E.embed 8 .fst x) using (value; read; cancels)

    zero-image : E.embed 16 .fst (0ₕ∙ 16) ≡ A.0g
    zero-image = IsGroupHom.pres1 (E.embed 16 .snd)

    seven-one : C.value (7 ∷ 1 ∷ []) ≡ A.0g
    seven-one = sym (E.word-agrees 8 (7 ∷ 1 ∷ []) x)
      ∙ cong (E.embed 16 .fst) (cong (SqRed⁺ 9 7) one
        ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 9 7 .snd)) ∙ zero-image

    six-two : C.value (6 ∷ 2 ∷ []) ≡ A.0g
    six-two = sym (E.word-agrees 8 (6 ∷ 2 ∷ []) x)
      ∙ cong (E.embed 16 .fst) (cong (SqRed⁺ 10 6) two
        ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} 10 6 .snd)) ∙ zero-image

    tail-zero : C.read ((7 ∷ 1 ∷ []) ∷ (6 ∷ 2 ∷ []) ∷ []) ≡ A.0g
    tail-zero = cong₂ A._+_ seven-one (A.+IdR _ ∙ six-two) ∙ A.+IdL A.0g
