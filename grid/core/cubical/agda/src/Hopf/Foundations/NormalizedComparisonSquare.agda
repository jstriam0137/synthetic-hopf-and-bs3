{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedComparisonSquare where

-- The relevant pointwise Kan structure makes these complete normalized
-- left-unit squares natural under input precomposition.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.NormalizedKan as Kan

private
  variable ℓX ℓS ℓB ℓT : Level

normalizedComparisonSquare :
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  {unit : X → S} {constant : X → B}
  {left right : NormalizedMap unit constant}
  (comparison : left ≡ right) (x : X) →
  PathP (λ i → snd left x i ≡ snd right x i)
    refl (cong (λ pair → fst pair (unit x)) comparison)
normalizedComparisonSquare comparison x i k = snd (comparison k) x i

normalizedComparisonLeftUnit :
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  {unit : X → S} {constant : X → B}
  {left right : NormalizedMap unit constant}
  (comparison : left ≡ right) (x : X) →
  PathP (λ i → snd left x i ≡ snd right x i)
    refl (refl ∙ cong (λ pair → fst pair (unit x)) comparison)
normalizedComparisonLeftUnit {unit = unit} {constant = constant} comparison x i k =
  snd (Kan.Structure.concatenate unit constant refl comparison k) x i

leftUnitNormalized :
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  {unit : X → S} {constant : X → B}
  {left right : NormalizedMap unit constant} →
  left ≡ right → left ≡ right
leftUnitNormalized comparison k =
  (λ s → (refl ∙ cong (λ pair → fst pair s) comparison) k) ,
  (λ x i → normalizedComparisonLeftUnit comparison x i k)

abstract
  leftUnitNormalizedPath :
    {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
    {unit : X → S} {constant : X → B}
    {left right : NormalizedMap unit constant}
    (comparison : left ≡ right) → comparison ≡ leftUnitNormalized comparison
  leftUnitNormalizedPath {unit = unit} {constant = constant} comparison =
    Kan.Structure.leftUnit unit constant comparison

  leftUnitPrecompose :
    {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
    (unit : X → S) (pre : S → T) (constant : X → B)
    {left right : NormalizedMap (λ x → pre (unit x)) constant}
    (comparison : left ≡ right) →
    cong (cong (strictPrecomposeNormalized unit pre constant))
      (leftUnitNormalizedPath comparison)
    ≡ leftUnitNormalizedPath
      (cong (strictPrecomposeNormalized unit pre constant) comparison)
  leftUnitPrecompose unit pre constant comparison = refl
