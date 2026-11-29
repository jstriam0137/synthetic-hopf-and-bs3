{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.WhiteheadSuspension where

-- Bridge the library's ordinary-suspension nullhomotopy of generalized
-- Whitehead products to the actual suspMapπ' homomorphism used here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Susp
open import Cubical.HITs.Join using (join∙; inl; inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Whitehead
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)

-- The reduced formula sends both suspension poles to north; its path
-- to ordinary suspension moves the southern value along merid(pt A).
suspMap-to-suspFun : {A : Pointed₀} (n : ℕ)
  (f : S₊∙ (suc n) →∙ A)
  → suspMap n f ≡ suspFun∙ (fst f)
fst (suspMap-to-suspFun n f j) north = north
fst (suspMap-to-suspFun {A = A} n f j) south = merid (pt A) j
fst (suspMap-to-suspFun {A = A} n f j) (merid a i) =
  compPath-filler (merid (fst f a)) (sym (merid (pt A))) (~ j) i
snd (suspMap-to-suspFun n f j) = refl

private
  suspFun-pointed-composition : {A B C : Type₀} (f : B → C) (g : A → B)
    → suspFun∙ (λ x → f (g x)) ≡ suspFun∙ f ∘∙ suspFun∙ g
  suspFun-pointed-composition f g = ΣPathP (suspFunComp f g , rUnit refl)

  constant-after-suspension : {A B C : Type₀} (g : A → B)
    → const∙ (Susp∙ B) (Susp∙ C) ∘∙ suspFun∙ g
      ≡ const∙ (Susp∙ A) (Susp∙ C)
  constant-after-suspension g = ΣPathP (refl , sym (rUnit refl))

module Product (n m : ℕ) (X : Pointed₀)
  (f : S₊∙ (suc (suc n)) →∙ X)
  (g : S₊∙ (suc (suc m)) →∙ X) where

  private
    pre : join∙ (S₊∙ (suc n)) (S₊∙ (suc m)) →∙ X
    pre = [_∣_]-pre {n = suc n} {m = suc m} f g

    generalized : join∙ (S₊∙ (suc n)) (S₊∙ (suc m)) →∙ X
    generalized = _·w_ {A = S₊∙ (suc n)} {B = S₊∙ (suc m)} f g

    pre-is-generalized : pre ≡ generalized
    pre-is-generalized = ΣPathP
      (funExt (λ { (inl x) → refl
                 ; (inr x) → refl
                 ; (push a b i) → refl }) , refl)

    pre-suspension-null : suspFun∙ (fst pre) ≡ const∙ _ _
    pre-suspension-null =
      cong suspFun∙ (cong fst pre-is-generalized)
      ∙ isConst-Susp·w {A = S₊∙ (suc n)} {B = S₊∙ (suc m)} f g

  ordinary-suspension-null : suspFun∙ (fst [ f ∣ g ]) ≡ const∙ _ _
  ordinary-suspension-null =
    suspFun-pointed-composition (fst pre) (sphere→Join (suc n) (suc m))
    ∙ cong (λ h → h ∘∙ suspFun∙ (sphere→Join (suc n) (suc m))) pre-suspension-null
    ∙ constant-after-suspension (sphere→Join (suc n) (suc m))

  reduced-suspension-null : suspMap (suc n + suc m) [ f ∣ g ] ≡ const∙ _ _
  reduced-suspension-null =
    suspMap-to-suspFun (suc n + suc m) [ f ∣ g ] ∙ ordinary-suspension-null

  whitehead-product-in-suspension-kernel :
    isInKer (suspMapπ'Hom (suc n + suc m)) ∣ [ f ∣ g ] ∣₂
  whitehead-product-in-suspension-kernel = cong ∣_∣₂ reduced-suspension-null

module Quaternionic = Product 2 2 (S₊∙ 4) (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4))

quaternionic-whitehead-square : π' 7 (S₊∙ 4)
quaternionic-whitehead-square = ∣ [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ] ∣₂

quaternionic-whitehead-square-suspends-to-zero :
  isInKer (suspMapπ'Hom 6) quaternionic-whitehead-square
quaternionic-whitehead-square-suspends-to-zero =
  Quaternionic.whitehead-product-in-suspension-kernel
