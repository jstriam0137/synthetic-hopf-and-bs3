{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddGraph16 where

-- Double suspension on the sixteenth diagonal. The column at
-- word length j requires inversion of j on coefficients.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; isSetℕ; _+_; module PlusBis)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import MultipleLift using (Divides; module By)
open import StemSeven.TorsionTransfer using (Inverse; compose)
import WordIntervals
import DoubleWordRange as Test

E² = λ (g : ℕ) → Test.At.V.E g (15 + g) 0

module From3 where
  private
    commute : {A : Type₀} (x y : coHom 4 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 4 4 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 4 4) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Inverse m 5 → Test.At.Test 0 15 m
    test m half third fourth fifth A h = tail 4 3 0 refl (block 3 fifth (block 2 fourth (block 1 third (block 0 half first))))
      where open WordIntervals.On 0 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Inverse m 5 → Divides m (E² 0)
    lift m half third fourth fifth = Test.At.transfer 0 15 m (test m half third fourth fifth)

module From5 where
  private
    commute : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 6 6 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Test.At.Test 2 17 m
    test m half third fourth A h = tail 3 1 4 refl (block 2 fourth (block 1 third (block 0 half first)))
      where open WordIntervals.On 2 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Inverse m 4 → Divides m (E² 2)
    lift m half third fourth = Test.At.transfer 2 17 m (test m half third fourth)

module From7 where
  private
    commute : {A : Type₀} (x y : coHom 8 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 8 8 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 8 8) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Inverse m 3 → Test.At.Test 4 19 m
    test m half third A h = tail 2 3 4 refl (block 1 third (block 0 half first))
      where open WordIntervals.On 4 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Inverse m 3 → Divides m (E² 4)
    lift m half third = Test.At.transfer 4 19 m (test m half third)

module From9 where
  private
    commute : {A : Type₀} (x y : coHom 10 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 10 10 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 10 10) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Test.At.Test 6 21 m
    test m half A h = tail 1 9 0 refl (block 0 half first)
      where open WordIntervals.On 6 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 6)
    lift m half = Test.At.transfer 6 21 m (test m half)

module From11 where
  private
    commute : {A : Type₀} (x y : coHom 12 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 12 12 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 12 12) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Test.At.Test 8 23 m
    test m half A h = tail 1 7 4 refl (block 0 half first)
      where open WordIntervals.On 8 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 8)
    lift m half = Test.At.transfer 8 23 m (test m half)

module From13 where
  private
    commute : {A : Type₀} (x y : coHom 14 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 14 14 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 14 14) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Test.At.Test 10 25 m
    test m half A h = tail 1 5 8 refl (block 0 half first)
      where open WordIntervals.On 10 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 10)
    lift m half = Test.At.transfer 10 25 m (test m half)

module From15 where
  private
    commute : {A : Type₀} (x y : coHom 16 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 16 16 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 16 16) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Test.At.Test 12 27 m
    test m half A h = tail 1 3 12 refl (block 0 half first)
      where open WordIntervals.On 12 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 12)
    lift m half = Test.At.transfer 12 27 m (test m half)

module From17 where
  private
    commute : {A : Type₀} (x y : coHom 18 A) → x ⌣ y ≡ y ⌣ x
    commute {A} x y = gradedComm-⌣ 18 18 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 18 18) refl)
      ∙ transportRefl _

  abstract
    test : (m : ℕ) → Inverse m 2 → Test.At.Test 14 29 m
    test m half A h = tail 1 1 16 refl (block 0 half first)
      where open WordIntervals.On 14 commute m A h

    lift : (m : ℕ) → Inverse m 2 → Divides m (E² 14)
    lift m half = Test.At.transfer 14 29 m (test m half)

rise₁₇ = E² 14
rise₁₅ = compGroupHom (E² 12) rise₁₇
rise₁₃ = compGroupHom (E² 10) rise₁₅
rise₁₁ = compGroupHom (E² 8) rise₁₃
f = compGroupHom (E² 6) rise₁₁
lift₇ = compGroupHom (E² 4) f
lift₅ = compGroupHom (E² 2) lift₇
lift₃ = compGroupHom (E² 0) lift₅

abstract
  up₁₇ : (p : ℕ) → Inverse p 2 → Divides p rise₁₇
  up₁₇ p h = From17.lift p h

  up₁₅ : (p : ℕ) → Inverse p 2 → Divides p rise₁₅
  up₁₅ p h = By.compose p (E² 12) rise₁₇
    (From15.lift p h) (up₁₇ p h)

  up₁₃ : (p : ℕ) → Inverse p 2 → Divides p rise₁₃
  up₁₃ p h = By.compose p (E² 10) rise₁₅
    (From13.lift p h) (up₁₅ p h)

  up₁₁ : (p : ℕ) → Inverse p 2 → Divides p rise₁₁
  up₁₁ p h = By.compose p (E² 8) rise₁₃
    (From11.lift p h) (up₁₃ p h)

  up : (p : ℕ) → Inverse p 2 → Divides p f
  up p h = By.compose p (E² 6) rise₁₁
    (From9.lift p h) (up₁₁ p h)

  from-seven : (p : ℕ) → Inverse p 2 → Inverse p 3 → Divides p lift₇
  from-seven p h t = By.compose p (E² 4) f
    (From7.lift p h t) (up p h)

  from-five : (p : ℕ) → Inverse p 2 → Inverse p 3 → Divides p lift₅
  from-five p h t = By.compose p (E² 2) lift₇
    (From5.lift p h t (compose h h)) (from-seven p h t)

  from-three : (p : ℕ) → Inverse p 2 → Inverse p 3 → Inverse p 5 → Divides p lift₃
  from-three p h t q = By.compose p (E² 0) lift₅
    (From3.lift p h t (compose h h) q) (from-five p h t)
