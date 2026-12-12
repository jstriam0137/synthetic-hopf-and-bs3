{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedPostcomposition where

-- Equivalences preserve complete normalized operators.  In particular,
-- lifting a cone along a pullback equivalence determines both the map
-- and its constant-input path, together, up to a contractible choice.
-- The normalizing map need not be an equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Data.Sigma
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)

private
  variable
    ℓI ℓS ℓA ℓB : Level

normalizedPost : {I : Type ℓI} {S : Type ℓS} {A : Type ℓA} {B : Type ℓB}
  (unit : I → S) (reference : I → A) (f : A → B)
  → NormalizedMap unit reference → NormalizedMap unit (f ∘ reference)
normalizedPost unit reference f (g , normal) =
  (f ∘ g) , λ x → cong f (normal x)

normalizedPostEquiv : {I : Type ℓI} {S : Type ℓS} {A : Type ℓA} {B : Type ℓB}
  (unit : I → S) (reference : I → A) (e : A ≃ B)
  → NormalizedMap unit reference ≃ NormalizedMap unit (equivFun e ∘ reference)
normalizedPostEquiv unit reference e =
  Σ-cong-equiv (postCompEquiv e) (λ g → equivΠCod λ x → congEquiv e)

normalizedPostReadback : {I : Type ℓI} {S : Type ℓS} {A : Type ℓA} {B : Type ℓB}
  (unit : I → S) (reference : I → A) (e : A ≃ B)
  (g : NormalizedMap unit reference)
  → equivFun (normalizedPostEquiv unit reference e) g
    ≡ normalizedPost unit reference (equivFun e) g
normalizedPostReadback unit reference e g = refl

normalizedLiftContractible : {I : Type ℓI} {S : Type ℓS} {A : Type ℓA} {B : Type ℓB}
  (unit : I → S) (reference : I → A) (e : A ≃ B)
  (cone : NormalizedMap unit (equivFun e ∘ reference))
  → isContr (fiber (normalizedPost unit reference (equivFun e)) cone)
normalizedLiftContractible unit reference e cone =
  snd (normalizedPostEquiv unit reference e) .equiv-proof cone

compareNormalizedLifts : {I : Type ℓI} {S : Type ℓS} {A : Type ℓA} {B : Type ℓB}
  (unit : I → S) (reference : I → A) (e : A ≃ B)
  (g h : NormalizedMap unit reference)
  → normalizedPost unit reference (equivFun e) g
      ≡ normalizedPost unit reference (equivFun e) h
  → g ≡ h
compareNormalizedLifts unit reference e g h same =
  sym (retEq (normalizedPostEquiv unit reference e) g)
    ∙ cong (invEq (normalizedPostEquiv unit reference e)) same
    ∙ retEq (normalizedPostEquiv unit reference e) h
