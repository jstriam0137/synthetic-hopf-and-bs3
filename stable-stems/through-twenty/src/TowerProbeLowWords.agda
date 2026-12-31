{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeLowWords where

-- A witness to nonvanishing is the corresponding coefficient in
-- the admissible basis, evaluated after Adem reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
open IsGroupHom

u48 = ∣ idfun∙ (K 48) ∣₂
u51 = ∣ idfun∙ (K 51) ∣₂

abstract
  r53 : ¬ ((SqRed⁺ 51 2 (SqRed⁺ 48 3 u48)) ≡ 0ₕ∙ 53)
  r53 z = true≢false (sym (E.compute 3 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 51 2 (SqRed⁺ 48 3 u48)) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 47 5
    word : Word
    word = 2 ∷ 3 ∷ []
    value : Word → Bool
    value (5 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 47 5 (42 , refl)) value
    module E = A.Read (fst test) value (snd test)

abstract
  r54 : ¬ ((SqRed⁺ 51 3 (SqRed⁺ 48 3 u48)) ≡ 0ₕ∙ 54)
  r54 z = true≢false (sym (E.compute 3 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 51 3 (SqRed⁺ 48 3 u48)) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 47 6
    word : Word
    word = 3 ∷ 3 ∷ []
    value : Word → Bool
    value (5 ∷ 1 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 47 6 (41 , refl)) value
    module E = A.Read (fst test) value (snd test)

abstract
  v53 : ¬ ((SqRed⁺ 51 2 u51) ≡ 0ₕ∙ 53)
  v53 z = true≢false (sym (E.compute 3 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 51 2 u51) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 50 2
    word : Word
    word = 2 ∷ []
    value : Word → Bool
    value (2 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 50 2 (48 , refl)) value
    module E = A.Read (fst test) value (snd test)

abstract
  v54 : ¬ ((SqRed⁺ 53 1 (SqRed⁺ 51 2 u51)) ≡ 0ₕ∙ 54)
  v54 z = true≢false (sym (E.compute 3 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51)) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 50 3
    word : Word
    word = 1 ∷ 2 ∷ []
    value : Word → Bool
    value (3 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 50 3 (47 , refl)) value
    module E = A.Read (fst test) value (snd test)
