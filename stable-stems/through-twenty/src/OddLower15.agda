{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddLower15 where

-- Double suspension on the fifteenth diagonal. The column at
-- word length j requires inversion of j on coefficients.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; isSetℕ; _+_; module PlusBis)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import LoopDetection using (Killed)
open import MultipleLift using (Divides; module By)
open import StemSeven.TorsionTransfer using (Inverse; compose)
open import WordRange using (_▻_)
import DoubleWordRange as Test
import WordColumns

open import OddGraph15 using (E²; f; up)

module From3 where
  private
    commute : {A : Type₀} (x y : coHom 4 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 4 4 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 4 4) refl)
      ∙ transportRefl _

    module F = Test.At 0 14 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3) (fourth : Inverse m 4) (fifth : Inverse m 5)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 0 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 23
        all = R.through
          ▻ away 0 0 2 refl
          ▻ away 0 1 1 refl
          ▻ away 0 2 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 2 refl
          ▻ away 1 1 1 refl
          ▻ away 1 2 0 refl
          ▻ C.column 1 third
          ▻ away 2 0 2 refl
          ▻ away 2 1 1 refl
          ▻ away 2 2 0 refl
          ▻ C.column 2 fourth
          ▻ away 3 0 2 refl
          ▻ away 3 1 1 refl
          ▻ away 3 2 0 refl
          ▻ C.column 3 fifth
          ▻ away 4 0 2 refl
          ▻ away 4 1 1 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Inverse m 5 → Divides m (E² 0)
    lift m half third fourth fifth = F.transfer m (At.all m half third fourth fifth)

module From5 where
  private
    commute : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 6 6 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl)
      ∙ transportRefl _

    module F = Test.At 2 16 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3) (fourth : Inverse m 4)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 2 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 25
        all = R.through
          ▻ away 0 0 4 refl
          ▻ away 0 1 3 refl
          ▻ away 0 2 2 refl
          ▻ away 0 3 1 refl
          ▻ away 0 4 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 4 refl
          ▻ away 1 1 3 refl
          ▻ away 1 2 2 refl
          ▻ away 1 3 1 refl
          ▻ away 1 4 0 refl
          ▻ C.column 1 third
          ▻ away 2 0 4 refl
          ▻ away 2 1 3 refl
          ▻ away 2 2 2 refl
          ▻ away 2 3 1 refl
          ▻ away 2 4 0 refl
          ▻ C.column 2 fourth

  abstract
    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Divides m (E² 2)
    lift m half third fourth = F.transfer m (At.all m half third fourth)

module From7 where
  private
    commute : {A : Type₀} (x y : coHom 8 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 8 8 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 8 8) refl)
      ∙ transportRefl _

    module F = Test.At 4 18 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2) (third : Inverse m 3)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 4 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 27
        all = R.through
          ▻ away 0 0 6 refl
          ▻ away 0 1 5 refl
          ▻ away 0 2 4 refl
          ▻ away 0 3 3 refl
          ▻ away 0 4 2 refl
          ▻ away 0 5 1 refl
          ▻ away 0 6 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 6 refl
          ▻ away 1 1 5 refl
          ▻ away 1 2 4 refl
          ▻ away 1 3 3 refl
          ▻ away 1 4 2 refl
          ▻ away 1 5 1 refl
          ▻ away 1 6 0 refl
          ▻ C.column 1 third
          ▻ away 2 0 6 refl
          ▻ away 2 1 5 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Divides m (E² 4)
    lift m half third = F.transfer m (At.all m half third)

lift₇ = compGroupHom (E² 4) f
lift₅ = compGroupHom (E² 2) lift₇
lift₃ = compGroupHom (E² 0) lift₅

abstract
  from-seven : (p : ℕ) → Inverse p 2 → Inverse p 3 → Divides p lift₇
  from-seven p h t = By.compose p (E² 4) f (From7.lift p h t) (up p h)

  from-five : (p : ℕ) → Inverse p 2 → Inverse p 3 → Divides p lift₅
  from-five p h t = By.compose p (E² 2) lift₇ (From5.lift p h t (compose h h))
    (from-seven p h t)

  from-three : (p : ℕ) → Inverse p 2 → Inverse p 3 → Inverse p 5 → Divides p lift₃
  from-three p h t q = By.compose p (E² 0) lift₅ (From3.lift p h t (compose h h) q)
    (from-five p h t)
