{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddGraph15 where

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

E² = λ (g : ℕ) → Test.At.V.E g (14 + g) 0

module From9 where
  private
    commute : {A : Type₀} (x y : coHom 10 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 10 10 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 10 10) refl)
      ∙ transportRefl _

    module F = Test.At 6 20 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 6 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 29
        all = R.through
          ▻ away 0 0 8 refl
          ▻ away 0 1 7 refl
          ▻ away 0 2 6 refl
          ▻ away 0 3 5 refl
          ▻ away 0 4 4 refl
          ▻ away 0 5 3 refl
          ▻ away 0 6 2 refl
          ▻ away 0 7 1 refl
          ▻ away 0 8 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 8 refl
          ▻ away 1 1 7 refl
          ▻ away 1 2 6 refl
          ▻ away 1 3 5 refl
          ▻ away 1 4 4 refl
          ▻ away 1 5 3 refl
          ▻ away 1 6 2 refl
          ▻ away 1 7 1 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 6)
    lift m half = F.transfer m (At.all m half)

module From11 where
  private
    commute : {A : Type₀} (x y : coHom 12 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 12 12 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 12 12) refl)
      ∙ transportRefl _

    module F = Test.At 8 22 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 8 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 31
        all = R.through
          ▻ away 0 0 10 refl
          ▻ away 0 1 9 refl
          ▻ away 0 2 8 refl
          ▻ away 0 3 7 refl
          ▻ away 0 4 6 refl
          ▻ away 0 5 5 refl
          ▻ away 0 6 4 refl
          ▻ away 0 7 3 refl
          ▻ away 0 8 2 refl
          ▻ away 0 9 1 refl
          ▻ away 0 10 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 10 refl
          ▻ away 1 1 9 refl
          ▻ away 1 2 8 refl
          ▻ away 1 3 7 refl
          ▻ away 1 4 6 refl
          ▻ away 1 5 5 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 8)
    lift m half = F.transfer m (At.all m half)

module From13 where
  private
    commute : {A : Type₀} (x y : coHom 14 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 14 14 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 14 14) refl)
      ∙ transportRefl _

    module F = Test.At 10 24 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 10 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 33
        all = R.through
          ▻ away 0 0 12 refl
          ▻ away 0 1 11 refl
          ▻ away 0 2 10 refl
          ▻ away 0 3 9 refl
          ▻ away 0 4 8 refl
          ▻ away 0 5 7 refl
          ▻ away 0 6 6 refl
          ▻ away 0 7 5 refl
          ▻ away 0 8 4 refl
          ▻ away 0 9 3 refl
          ▻ away 0 10 2 refl
          ▻ away 0 11 1 refl
          ▻ away 0 12 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 12 refl
          ▻ away 1 1 11 refl
          ▻ away 1 2 10 refl
          ▻ away 1 3 9 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 10)
    lift m half = F.transfer m (At.all m half)

module From15 where
  private
    commute : {A : Type₀} (x y : coHom 16 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 16 16 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 16 16) refl)
      ∙ transportRefl _

    module F = Test.At 12 26 using (module W; transfer)
    module At (m : ℕ) (half : Inverse m 2)
      (A : AbGroup ℓ-zero) (h : Killed m (AbGroup→Group A)) where
      module C = WordColumns.At.WithCoefficients 12 commute m A h
      module R = F.W.At m A
      open R using (away)

      abstract
        all : R.R.H.C.All 35
        all = R.through
          ▻ away 0 0 14 refl
          ▻ away 0 1 13 refl
          ▻ away 0 2 12 refl
          ▻ away 0 3 11 refl
          ▻ away 0 4 10 refl
          ▻ away 0 5 9 refl
          ▻ away 0 6 8 refl
          ▻ away 0 7 7 refl
          ▻ away 0 8 6 refl
          ▻ away 0 9 5 refl
          ▻ away 0 10 4 refl
          ▻ away 0 11 3 refl
          ▻ away 0 12 2 refl
          ▻ away 0 13 1 refl
          ▻ away 0 14 0 refl
          ▻ C.column 0 half
          ▻ away 1 0 14 refl
          ▻ away 1 1 13 refl

  abstract
    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 12)
    lift m half = F.transfer m (At.all m half)

f = compGroupHom (E² 6) (compGroupHom (E² 8) (compGroupHom (E² 10) (E² 12)))

abstract
  up : (m : ℕ) → Inverse m 2 → Divides m f
  up m h = By.compose m (E² 6) (compGroupHom (E² 8) (compGroupHom (E² 10) (E² 12))) (From9.lift m h)
    (By.compose m (E² 8) (compGroupHom (E² 10) (E² 12)) (From11.lift m h)
      (By.compose m (E² 10) (E² 12) (From13.lift m h) (From15.lift m h)))
