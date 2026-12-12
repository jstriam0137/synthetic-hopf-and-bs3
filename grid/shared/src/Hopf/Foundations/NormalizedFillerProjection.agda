{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedFillerProjection where

-- Keep the top projection of an explicitly lifted program path neutral
-- when it is instantiated at a large normalized environment type.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as F

private
  variable ℓX ℓS ℓE ℓA ℓB : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module K = F.Structure unit constant

  abstract
    targetTop : {A : Type ℓA} {B : Type ℓB}
      (g : A → B) (interpret : B → NormalizedMap unit constant)
      {a b c : A} (p : a ≡ b) (q : b ≡ c)
      (local : interpret (g b) ≡ interpret (g c))
      (agreement : local ≡ cong (λ a → interpret (g a)) q) →
      cong fst (K.targetProgramPath g interpret p q local agreement)
      ≡ cong (cong interpret) (cong-∙ g p q)
    targetTop g interpret p q local agreement = refl
