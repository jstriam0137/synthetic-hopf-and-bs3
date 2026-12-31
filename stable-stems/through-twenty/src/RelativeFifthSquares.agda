{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module RelativeFifthSquares where

-- Changing the degree-63 observation by Sq³m never contributes
-- to Sq¹ once Sq²m is zero along the probe.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open IsGroupHom using (pres1)

module On (X : Pointed₀) where
  private
    module E = Reduced.At X using (embed; faithful; word-agrees)
    module U = Total.Construction (typ X) using (total)
    module A = AbGroupStr (U.total .snd)
    two = Exp.At.double-zero (typ X)
    module C = Check.At U.total (Adem.Construction.action (typ X)) two using (module With)

  abstract
    third : (x : coHomRed 60 ℤ/2 X) → SqRed⁺ 60 3 x ≡ SqRed⁺ 62 1 (SqRed⁺ 60 2 x)
    third x = E.faithful 63 _ _ (E.word-agrees 60 (3 ∷ []) x ∙ sym (A.+IdR _)
      ∙ cong (u A.+_) (sym (two v)) ∙ A.+Assoc u v v
      ∙ cong (A._+ v) (cong (u A.+_) (sym (A.+IdR v))
        ∙ W.cancels 3 ((3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ []) refl)
      ∙ A.+IdL v ∙ sym (E.word-agrees 60 (1 ∷ 2 ∷ []) x))
      where
      module W = C.With (E.embed 60 .fst x)
      u v : fst U.total
      u = W.value (3 ∷ [])
      v = W.value (1 ∷ 2 ∷ [])

    twice : (x : coHomRed 62 ℤ/2 X) → SqRed⁺ 63 1 (SqRed⁺ 62 1 x) ≡ 0ₕ∙ 64
    twice x = E.faithful 64 _ _ (E.word-agrees 62 (1 ∷ 1 ∷ []) x ∙ sym (A.+IdR _)
      ∙ W.cancels 2 ((1 ∷ 1 ∷ []) ∷ []) refl ∙ sym (pres1 (E.embed 64 .snd)))
      where module W = C.With (E.embed 62 .fst x)
