{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedAssociativity where

-- Coherent composition is proved on neutral function spaces.  In
-- applications this avoids repeatedly normalizing large environments.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙; rUnit)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition

private
  variable
    ℓX ℓS ℓT ℓU ℓB ℓD : Level

abstract
  composeAssociative : {X : Type ℓX} {S : Type ℓS}
    {T : Type ℓT} {U : Type ℓU} {B : Type ℓB}
    (unit : X → S) (one : X → T) (two : X → U) (constant : X → B)
    (first : NormalizedMap unit one) (second : NormalizedMap one two)
    (third : NormalizedMap two constant) →
    composeNormalized unit two constant
      (composeNormalized unit one two first second) third
    ≡ composeNormalized unit one constant first
      (composeNormalized one two constant second third)
  composeAssociative unit one two constant first second third i =
    (λ s → fst third (fst second (fst first s))) , λ x →
      (cong (λ p → snd third x ∙ p)
        (cong-∙ (fst third) (snd second x) (cong (fst second) (snd first x)))
      ∙ assoc (snd third x) (cong (fst third) (snd second x))
          (cong (λ s → fst third (fst second s)) (snd first x))) i

  strictPrecomposeAsComposition : {X : Type ℓX} {S : Type ℓS}
    {T : Type ℓT} {B : Type ℓB}
    (unit : X → S) (pre : S → T) (constant : X → B)
    (second : NormalizedMap (λ x → pre (unit x)) constant) →
    strictPrecomposeNormalized unit pre constant second
    ≡ composeNormalized unit (λ x → pre (unit x)) constant
        (pre , λ x → refl) second
  strictPrecomposeAsComposition unit pre constant second i =
    (λ s → fst second (pre s)) , λ x → rUnit (snd second x) i

  sourceThroughComposedEnvironment : {X : Type ℓX} {S : Type ℓS}
    {T : Type ℓT} {U : Type ℓU} {B : Type ℓB} {D : Type ℓD}
    (unit : X → S) (wholeConstant : X → T) (localConstant : X → U)
    (constant : X → B) (restrictSection : B → D)
    (wholeEnvironment : NormalizedMap unit wholeConstant)
    (localEnvironment : NormalizedMap unit localConstant)
    (restriction : NormalizedMap wholeConstant localConstant)
    (environmentPath : composeNormalized unit wholeConstant localConstant
      wholeEnvironment restriction ≡ localEnvironment)
    (wholeReader : NormalizedMap wholeConstant constant)
    (localReader : NormalizedMap localConstant (λ x → restrictSection (constant x)))
    (readerPath : postcomposeNormalized wholeConstant constant restrictSection wholeReader
      ≡ composeNormalized wholeConstant localConstant
        (λ x → restrictSection (constant x)) restriction localReader) →
    postcomposeNormalized unit constant restrictSection
      (composeNormalized unit wholeConstant constant wholeEnvironment wholeReader)
    ≡ composeNormalized unit localConstant (λ x → restrictSection (constant x))
        localEnvironment localReader
  sourceThroughComposedEnvironment unit wholeConstant localConstant constant restrictSection
    wholeEnvironment localEnvironment restriction environmentPath wholeReader localReader readerPath =
    postcomposeComposition unit wholeConstant constant restrictSection wholeEnvironment wholeReader
    ∙ cong (composeNormalized unit wholeConstant (λ x → restrictSection (constant x))
        wholeEnvironment) readerPath
    ∙ sym (composeAssociative unit wholeConstant localConstant
        (λ x → restrictSection (constant x)) wholeEnvironment restriction localReader)
    ∙ cong (λ e → composeNormalized unit localConstant
        (λ x → restrictSection (constant x)) e localReader) environmentPath
