{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleTenthSquare where

-- The integral divided square of the fifth James coordinate has
-- coefficient 252. Its pullback to the circle bundle is nonzero
-- because the tenth coordinate has order ten there.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (isSetℕ; snotz; module PlusBis)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₕ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; Integral)
open import StemSeven.MiddleCoordinates using (D₂; D₃)
open import StemSeven.JamesPowers using (mul; square; third; fourth; fifth)
open import StemSeven.MooreJamesGysin using (module Bundle; class₅)
open import NineJamesCoefficient using (D₆)
open import JamesMixedFourteen using (D₇)
open import NineJamesPowers using (sixth)
open import SeventhDividedPower using (seventh)
open import EighthDividedPower using (eighth; octic; module Next)
open import CircleWordOrder using (module Step; fourteen)
open import CircleSixteen using (D₈; sixteen)
open import CircleEighteen using (D₉; module Nine; seventeen; eighteen; module IntegralShift)
import DividedPowerStep as P

private
  module Ten = Next 15 9 octic Nine.word (λ _ _ → refl)
  decic = Ten.word
  ninth-product = Nine.coefficient eighth
  tenth-product = Ten.coefficient ninth-product

D₁₀ : coHom 20 L
D₁₀ = IntegralShift.from-word 20 decic

abstract
  nineteen : (x : coHom 19 L) → x ≡ 0ₕ 19
  nineteen = IntegralShift.raise-zero 17 seventeen

  twenty : Integral 20 D₁₀
  twenty = IntegralShift.next 18 decic Nine.word (λ _ _ → refl) eighteen

  ten : D₉ ⌣ D₁ ≡ mul 10 D₁₀
  ten = gradedComm-⌣ 18 2 D₉ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₉))
      (isSetℕ _ _ (PlusBis.+'-comm 2 18) refl)
    ∙ transportRefl _ ∙ tenth-product (fst encode)

module Twenty = Step 18 8 D₉ D₁₀ nineteen eighteen twenty ten

private
  abstract
    two : D₂ ⌣ D₅ ≡ mul 21 D₇
    two = P.At.step D₁ 1 9 (fst fourteen) D₁ D₅ D₆ D₂ D₇ 1 6 7 21 refl
      (square (fst encode)) (sixth (fst encode)) (seventh (fst encode))

    three : D₃ ⌣ D₅ ≡ mul 56 D₈
    three = P.At.step D₁ 3 9 (fst sixteen) D₂ D₅ D₇ D₃ D₈ 2 21 8 56 refl
      (third (fst encode)) two (eighth (fst encode))

    four : D₄ ⌣ D₅ ≡ mul 126 D₉
    four = P.At.step D₁ 5 9 (fst eighteen) D₃ D₅ D₈ D₄ D₉ 3 56 9 126 refl
      (fourth (fst encode)) three (ninth-product (fst encode))

abstract
  square-five : D₅ ⌣ D₅ ≡ mul 252 D₁₀
  square-five = P.At.step D₁ 7 9 (fst twenty) D₄ D₅ D₉ D₅ D₁₀ 4 126 10 252 refl
    (fifth (fst encode)) four (tenth-product (fst encode))

  detects : ¬ (class₅ ⌣ class₅ ≡ 0ₕ 20)
  detects e = snotz (cong fst (sym (Twenty.value 252) ∙ Twenty.detects (mul 252 D₁₀)
    (cong (fst (Bundle.p-hom 20)) (sym square-five) ∙ e)))
