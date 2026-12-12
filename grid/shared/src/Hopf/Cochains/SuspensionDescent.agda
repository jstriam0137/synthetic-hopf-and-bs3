{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.SuspensionDescent where

-- A specified homotopy pullback of two copies of a coefficient type
-- gives the actual suspension mapping-space chart, with its comparison
-- on constant functions.  No judgemental commuting-square assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.PullbackComparison

private
  variable
    ℓZ ℓP ℓA ℓL ℓR ℓB : Level

constantFunction : {Z : Type ℓZ} {P : Type ℓP} → P → Z → P
constantFunction p _ = p

suspensionDataIso : {Z : Type ℓZ} {P : Type ℓP}
  → Iso (Susp Z → P) (Pullback (constantFunction {Z = Z} {P = P}) constantFunction)
Iso.fun suspensionDataIso f = f north , f south , λ i z → f (merid z i)
Iso.inv suspensionDataIso (x , y , p) north = x
Iso.inv suspensionDataIso (x , y , p) south = y
Iso.inv suspensionDataIso (x , y , p) (merid z i) = p i z
Iso.sec suspensionDataIso (x , y , p) = refl
Iso.ret suspensionDataIso f = funExt λ { north → refl ; south → refl ; (merid z i) → refl }

suspensionDataConstant : {Z : Type ℓZ} {P : Type ℓP} (p : P)
  → Iso.fun (suspensionDataIso {Z = Z}) (constantFunction p) ≡ (p , p , refl)
suspensionDataConstant p = refl

module Descent
  {Z : Type ℓZ} {P : Type ℓP} {A : Type ℓA}
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  (pb : IsPullback {lb = lb} {rb = rb} al ar h)
  (reference : P → A)
  (leftGood : isEquiv (λ p → al (reference p)))
  (rightGood : isEquiv (λ p → ar (reference p)))
  (overlapModel : (Z → P) ≃ B)
  (overlapConstant : (p : P) → equivFun overlapModel (constantFunction p)
    ≡ lb (al (reference p)))
  where

  compareEnds : Pullback (constantFunction {Z = Z} {P = P}) constantFunction ≃ Pullback lb rb
  compareEnds = pullbackEquiv constantFunction constantFunction lb rb
    ((λ p → al (reference p)) , leftGood)
    ((λ p → ar (reference p)) , rightGood) overlapModel
    overlapConstant (λ p → overlapConstant p ∙ h (reference p))

  compareConstant : (p : P) → equivFun compareEnds (p , p , refl)
    ≡ pullbackMap {lb = lb} {rb = rb} al ar h (reference p)
  compareConstant p i = al (reference p) , ar (reference p) , path i
    where
    c = overlapConstant p
    path : (sym c ∙ refl) ∙ (c ∙ h (reference p)) ≡ h (reference p)
    path = cong (λ q → q ∙ (c ∙ h (reference p))) (sym (rUnit (sym c)))
      ∙ compPathl-cancel (sym c) (h (reference p))

  pullbackChart : A ≃ Pullback lb rb
  pullbackChart = pullbackMap {lb = lb} {rb = rb} al ar h , pb

  suspensionModel : (Susp Z → P) ≃ A
  suspensionModel = compEquiv (isoToEquiv suspensionDataIso)
    (compEquiv compareEnds (invEquiv pullbackChart))

  suspensionConstant : (p : P)
    → equivFun suspensionModel (constantFunction p) ≡ reference p
  suspensionConstant p =
    cong (invEq pullbackChart) (compareConstant p) ∙ retEq pullbackChart (reference p)
