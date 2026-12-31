{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbeLines where

-- The two projective coordinates on the suspended pair.
-- The 59-dimensional character is a pullback along Sq⁴,
-- so its compatibility with the final operation is definitional.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeBase using (module L; a; u; value; P)
open import SuspendedProjectiveClass using (K)

open import TowerProbeTests using (prefix; evaluate)
open import AdamsTerms using (H)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import TowerProbeMeasure as Measure
import ProjectiveOverlap

χ : AbGroupHom (H P 63) Scalars
χ = prefix 43 20 Measure.χ
χp : AbGroupHom (H P 59) Scalars
χp = compGroupHom (SqRed⁺Hom {A = P} 59 4) χ

abstract
  gap44 : (x : fst (H P 44)) → x ≡ 0ₕ∙ 44
  gap44 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 0 (K 44) (isConnectedEM 44) (hLevelEM ℤ/2 44) f)

  gap46 : (x : fst (H P 46)) → x ≡ 0ₕ∙ 46
  gap46 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 1 (K 46) (isConnectedEM 46) (hLevelEM ℤ/2 46) f)

  gap48 : (x : fst (H P 48)) → x ≡ 0ₕ∙ 48
  gap48 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 2 (K 48) (isConnectedEM 48) (hLevelEM ℤ/2 48) f)

  gap50 : (x : fst (H P 50)) → x ≡ 0ₕ∙ 50
  gap50 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 3 (K 50) (isConnectedEM 50) (hLevelEM ℤ/2 50) f)

  gap52 : (x : fst (H P 52)) → x ≡ 0ₕ∙ 52
  gap52 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 4 (K 52) (isConnectedEM 52) (hLevelEM ℤ/2 52) f)

  gap54 : (x : fst (H P 54)) → x ≡ 0ₕ∙ 54
  gap54 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 5 (K 54) (isConnectedEM 54) (hLevelEM ℤ/2 54) f)

  gap56 : (x : fst (H P 56)) → x ≡ 0ₕ∙ 56
  gap56 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 6 (K 56) (isConnectedEM 56) (hLevelEM ℤ/2 56) f)

  gap58 : (x : fst (H P 58)) → x ≡ 0ₕ∙ 58
  gap58 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 7 (K 58) (isConnectedEM 58) (hLevelEM ℤ/2 58) f)

  gap60 : (x : fst (H P 60)) → x ≡ 0ₕ∙ 60
  gap60 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 8 (K 60) (isConnectedEM 60) (hLevelEM ℤ/2 60) f)

  gap62 : (x : fst (H P 62)) → x ≡ 0ₕ∙ 62
  gap62 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 43 9 (K 62) (isConnectedEM 62) (hLevelEM ℤ/2 62) f)

  read8 : fst χp (SqRed⁺ 51 8 ∣ a ∣₂) ≡ true
  read8 = evaluate 43 8 ∣ u ∣₂ (4 ∷ 8 ∷ []) Measure.χ (SqRed⁺ 59 4 (SqRed⁺ 51 8 ∣ a ∣₂))
    (L.A.R.word-agrees 43 51 (4 ∷ 8 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (4 ∷ 8 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-4-8

  read62 : fst χp (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ a ∣₂)) ≡ true
  read62 = evaluate 43 8 ∣ u ∣₂ (4 ∷ 6 ∷ 2 ∷ []) Measure.χ (SqRed⁺ 59 4 (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ a ∣₂)))
    (L.A.R.word-agrees 43 51 (4 ∷ 6 ∷ 2 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (4 ∷ 6 ∷ 2 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-4-6-2

  read44 : fst χp (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ a ∣₂)) ≡ true
  read44 = evaluate 43 8 ∣ u ∣₂ (4 ∷ 4 ∷ 4 ∷ []) Measure.χ (SqRed⁺ 59 4 (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ a ∣₂)))
    (L.A.R.word-agrees 43 51 (4 ∷ 4 ∷ 4 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (4 ∷ 4 ∷ 4 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-4-4-4

  observe84 : fst χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ a ∣₂)) ≡ true
  observe84 = evaluate 43 8 ∣ u ∣₂ (8 ∷ 4 ∷ []) Measure.χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 ∣ a ∣₂))
    (L.A.R.word-agrees 43 51 (8 ∷ 4 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (8 ∷ 4 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-8-4

  observe624 : fst χ (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 51 4 ∣ a ∣₂))) ≡ true
  observe624 = evaluate 43 8 ∣ u ∣₂ (6 ∷ 2 ∷ 4 ∷ []) Measure.χ (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 51 4 ∣ a ∣₂)))
    (L.A.R.word-agrees 43 51 (6 ∷ 2 ∷ 4 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (6 ∷ 2 ∷ 4 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-6-2-4

  observe102 : fst χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ a ∣₂)) ≡ true
  observe102 = evaluate 43 8 ∣ u ∣₂ (10 ∷ 2 ∷ []) Measure.χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 ∣ a ∣₂))
    (L.A.R.word-agrees 43 51 (10 ∷ 2 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (10 ∷ 2 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-10-2

  observe12 : fst χ (SqRed⁺ 51 12 ∣ a ∣₂) ≡ false
  observe12 = evaluate 43 8 ∣ u ∣₂ (12 ∷ []) Measure.χ (SqRed⁺ 51 12 ∣ a ∣₂)
    (L.A.R.word-agrees 43 51 (12 ∷ []) ∣ a ∣₂
      ∙ cong (L.A.R.Words.evaluate 43 (12 ∷ [])) (cong (fst (L.A.R.embed 43 51)) value))
    ∙ Measure.left-12
