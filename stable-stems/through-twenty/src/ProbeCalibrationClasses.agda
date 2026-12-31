{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibrationClasses where

import BinaryFrames
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import SuspendedProjectiveClass using (K)
open IsGroupHom
open import ProbeCalibratedBasis

import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

-- The ten degree-60 operations on K51 × K53 × K59. Subscripts on
-- the first two families record the admissible squares, from the left.
data Label : Type where
  a₉ a₈₁ a₇₂ a₆₃ a₆₂₁ b₇ b₆₁ b₅₂ b₄₂₁ c₁ : Label

q₆ : Y →∙ K 59
q₆ = (λ y → snd (snd y)) , refl

word : Label → fst (H Y 60)
word a₉ = SqRed⁺ 51 9 ∣ q₃ ∣₂
word a₈₁ = SqRed⁺ 52 8 (SqRed⁺ 51 1 ∣ q₃ ∣₂)
word a₇₂ = SqRed⁺ 53 7 (SqRed⁺ 51 2 ∣ q₃ ∣₂)
word a₆₃ = SqRed⁺ 54 6 (SqRed⁺ 51 3 ∣ q₃ ∣₂)
word a₆₂₁ = SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 ∣ q₃ ∣₂))
word b₇ = SqRed⁺ 53 7 ∣ q₅ ∣₂
word b₆₁ = SqRed⁺ 54 6 (SqRed⁺ 53 1 ∣ q₅ ∣₂)
word b₅₂ = SqRed⁺ 55 5 (SqRed⁺ 53 2 ∣ q₅ ∣₂)
word b₄₂₁ = SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 ∣ q₅ ∣₂))
word c₁ = SqRed⁺ 59 1 ∣ q₆ ∣₂

private
  module A = At Y
  module V = AbGroupStr (snd A.V)
  module B = AbGroupStr (snd (H Y 60))
  module L = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 51) ∣ q₃ ∣₂) using (cancels; sound)
  module M = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 53) ∣ q₅ ∣₂)
  a = SqRed⁺ 51 4 ∣ q₃ ∣₂
  b = SqRed⁺ 53 2 ∣ q₅ ∣₂

  abstract
    right : (u v : fst A.V) → u V.+ v ≡ V.0g → u ≡ v
    right = BinaryFrames.ZeroSum.cancel A.V A.two

    first : SqRed⁺ 55 5 a ≡ word a₇₂
    first = A.R.faithful 60 _ _ (A.R.word-agrees 51 (5 ∷ 4 ∷ []) ∣ q₃ ∣₂
      ∙ sym (V.+IdR _) ∙ sym (L.sound 5 ((5 ∷ 4 ∷ []) ∷ []))
      ∙ L.sound 5 ((7 ∷ 2 ∷ []) ∷ []) ∙ V.+IdR _
      ∙ sym (A.R.word-agrees 51 (7 ∷ 2 ∷ []) ∣ q₃ ∣₂))

    second : SqRed⁺ 56 4 (SqRed⁺ 55 1 a) ≡ word a₉ +ₕ∙ (word a₈₁ +ₕ∙ word a₇₂)
    second = A.R.faithful 60 _ _ (A.R.word-agrees 51 (4 ∷ 1 ∷ 4 ∷ []) ∣ q₃ ∣₂
      ∙ right _ _ (L.cancels 6 ((4 ∷ 1 ∷ 4 ∷ []) ∷ (9 ∷ []) ∷
          (8 ∷ 1 ∷ []) ∷ (7 ∷ 2 ∷ []) ∷ []) refl)
      ∙ cong₂ V._+_ (sym (A.R.word-agrees 51 (9 ∷ []) ∣ q₃ ∣₂))
        (cong₂ V._+_ (sym (A.R.word-agrees 51 (8 ∷ 1 ∷ []) ∣ q₃ ∣₂))
          (V.+IdR _ ∙ sym (A.R.word-agrees 51 (7 ∷ 2 ∷ []) ∣ q₃ ∣₂))
        ∙ sym (pres· (snd (A.R.embed 60)) (word a₈₁) (word a₇₂)))
      ∙ sym (pres· (snd (A.R.embed 60)) (word a₉) (word a₈₁ +ₕ∙ word a₇₂)))

    third : SqRed⁺ 56 4 (SqRed⁺ 55 1 b) ≡ word b₅₂
    third = A.R.faithful 60 _ _ (A.R.word-agrees 53 (4 ∷ 1 ∷ 2 ∷ []) ∣ q₅ ∣₂
      ∙ sym (V.+IdR _) ∙ sym (M.sound 5 ((4 ∷ 1 ∷ 2 ∷ []) ∷ []))
      ∙ M.sound 5 ((5 ∷ 2 ∷ []) ∷ []) ∙ V.+IdR _
      ∙ sym (A.R.word-agrees 53 (5 ∷ 2 ∷ []) ∣ q₅ ∣₂))

abstract
  middle : κ₂ ≡ word a₇₂ +ₕ∙ word b₅₂
  middle = pres· (snd (SqRed⁺Hom {A = Y} 55 5)) a b ∙ cong (_+ₕ∙ word b₅₂) first

  last : κ₃ ≡ word a₉ +ₕ∙ (word a₈₁ +ₕ∙ κ₂)
  last = cong (SqRed⁺ 56 4) (pres· (snd (SqRed⁺Hom {A = Y} 55 1)) a b)
    ∙ pres· (snd (SqRed⁺Hom {A = Y} 56 4)) (SqRed⁺ 55 1 a) (SqRed⁺ 55 1 b)
    ∙ cong₂ _+ₕ∙_ second third
    ∙ sym (B.+Assoc (word a₉) (word a₈₁ +ₕ∙ word a₇₂) (word b₅₂))
    ∙ cong (word a₉ +ₕ∙_) (sym (B.+Assoc (word a₈₁) (word a₇₂) (word b₅₂)) ∙ cong (word a₈₁ +ₕ∙_) (sym middle))
