{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleEleventhPower where

-- The next divided power gives H²² of the circle bundle. This is
-- the first occurrence of eleven as an incidence.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₕ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (D₁; encode; Integral)
open import StemSeven.JamesPowers using (mul)
open import EighthDividedPower using (eighth; octic; module Next)
open import CircleWordOrder using (module Step)
open import CircleEighteen using (module Nine; module IntegralShift)
open import CircleTenthSquare using (D₁₀; nineteen; twenty)

module Ten = Next 15 9 octic Nine.word (λ _ _ → refl)
module Eleven = Next 17 10 Nine.word Ten.word (λ _ _ → refl)
D₁₁ : coHom 22 L
D₁₁ = IntegralShift.from-word 22 Eleven.word

abstract
  twenty-one : (x : coHom 21 L) → x ≡ 0ₕ 21
  twenty-one = IntegralShift.raise-zero 19 nineteen

  twenty-two : Integral 22 D₁₁
  twenty-two = IntegralShift.next 20 Eleven.word Ten.word (λ _ _ → refl) twenty

  eleven : D₁₀ ⌣ D₁ ≡ mul 11 D₁₁
  eleven = gradedComm-⌣ 20 2 D₁₀ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₁₀))
      (isSetℕ _ _ (PlusBis.+'-comm 2 20) refl)
    ∙ transportRefl _ ∙ Eleven.coefficient (Ten.coefficient (Nine.coefficient eighth)) (fst encode)

module TwentyTwo = Step 20 9 D₁₀ D₁₁ twenty-one twenty twenty-two eleven
