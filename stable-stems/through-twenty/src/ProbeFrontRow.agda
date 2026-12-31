{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontRow where

-- The fourth incidence only sees three of the free coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import ProbeFrontCore using (L; module At-point)
open import SteenrodChains using (_#_)
open import StableProfiles using (P2; R3)
import LoopFamilyReadout as F

entry : (i : ℕ) → L →∙ K (F.d i)
entry 3 = At-point.a3 , refl
entry 4 = At-point.a4 , refl
entry 5 = At-point.a5 , refl
entry 6 = At-point.a6 , refl
entry _ = const∙ _ _

private module A = At L
private module C = A.Classes P2 42 (λ i → ∣ entry i ∣₂) using (actual; expression; term)
module V = AbGroupStr (snd (H L 55))
row = C.expression 12 (R3 4)

private
  abstract
    a5 : C.term 12 (5 # (2 ∷ [])) ≡ SqRed⁺ 53 2 ∣ entry 5 ∣₂
    a5 = A.R.faithful 55 _ _ (C.actual 12 (5 # (2 ∷ [])) refl
      ∙ sym (A.R.word-agrees 53 (2 ∷ []) ∣ entry 5 ∣₂))
    a4 : C.term 12 (4 # (3 ∷ [])) ≡ SqRed⁺ 52 3 ∣ entry 4 ∣₂
    a4 = A.R.faithful 55 _ _ (C.actual 12 (4 # (3 ∷ [])) refl
      ∙ sym (A.R.word-agrees 52 (3 ∷ []) ∣ entry 4 ∣₂))
    a3 : C.term 12 (3 # (4 ∷ [])) ≡ SqRed⁺ 51 4 ∣ entry 3 ∣₂
    a3 = A.R.faithful 55 _ _ (C.actual 12 (3 # (4 ∷ [])) refl
      ∙ sym (A.R.word-agrees 51 (4 ∷ []) ∣ entry 3 ∣₂))
    a2 : C.term 12 (2 # (7 ∷ [])) ≡ V.0g
    a2 = A.R.faithful 55 _ _ (C.actual 12 (2 # (7 ∷ [])) refl
      ∙ sym (A.R.word-agrees 48 (7 ∷ []) ∣ entry 2 ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = L} 48 7))
    a1 : C.term 12 (1 # (8 ∷ [])) ≡ V.0g
    a1 = A.R.faithful 55 _ _ (C.actual 12 (1 # (8 ∷ [])) refl
      ∙ sym (A.R.word-agrees 47 (8 ∷ []) ∣ entry 1 ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = L} 47 8))
    clear : C.expression 12 (2 # (7 ∷ []) ∷ 1 # (8 ∷ []) ∷ []) ≡ V.0g
    clear = cong₂ V._+_ a2 (cong (V._+ V.0g) a1 ∙ V.+IdL _) ∙ V.+IdL _

abstract
  reads : row ≡ SqRed⁺ 53 2 ∣ entry 5 ∣₂ V.+ (SqRed⁺ 52 3 ∣ entry 4 ∣₂ V.+ SqRed⁺ 51 4 ∣ entry 3 ∣₂)
  reads = cong₂ V._+_ a5 (cong₂ V._+_ a4 (cong₂ V._+_ a3 clear ∙ V.+IdR _))
