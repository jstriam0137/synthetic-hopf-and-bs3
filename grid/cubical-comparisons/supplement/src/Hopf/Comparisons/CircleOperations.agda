{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.CircleOperations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (wedgeconFun; wedgeconLeft; wedgeconRight)
open import Cubical.HITs.S1 using (S¹; base; isGroupoidS¹)
open import Cubical.Homotopy.HSpace using (HSpace; S1-HSpace)

module Comparison (H K : HSpace (S₊∙ 1)) where
  leftAxis : (x : S¹) → HSpace.μ H base x ≡ HSpace.μ K base x
  leftAxis x = HSpace.μₗ H x ∙ sym (HSpace.μₗ K x)

  rightAxis : (x : S¹) → HSpace.μ H x base ≡ HSpace.μ K x base
  rightAxis x = HSpace.μᵣ H x ∙ sym (HSpace.μᵣ K x)

  corner : rightAxis base ≡ leftAxis base
  corner i = HSpace.μₗᵣ H (~ i) ∙ sym (HSpace.μₗᵣ K (~ i))

  multiply : (x y : S¹) → HSpace.μ H x y ≡ HSpace.μ K x y
  multiply = wedgeconFun 0 0 (λ x y → isGroupoidS¹ (HSpace.μ H x y) (HSpace.μ K x y))
    leftAxis rightAxis corner

  restrictLeft : (y : S¹) → multiply base y ≡ leftAxis y
  restrictLeft = wedgeconLeft 0 0 (λ x y → isGroupoidS¹ (HSpace.μ H x y) (HSpace.μ K x y))
    leftAxis rightAxis corner

  restrictRight : (x : S¹) → multiply x base ≡ rightAxis x
  restrictRight = wedgeconRight 0 0 (λ x y → isGroupoidS¹ (HSpace.μ H x y) (HSpace.μ K x y))
    leftAxis rightAxis corner

swap : HSpace (S₊∙ 1) → HSpace (S₊∙ 1)
HSpace.μ (swap H) x y = HSpace.μ H y x
HSpace.μₗ (swap H) = HSpace.μᵣ H
HSpace.μᵣ (swap H) = HSpace.μₗ H
HSpace.μₗᵣ (swap H) = sym (HSpace.μₗᵣ H)
