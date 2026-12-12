{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedStrictComposite where

-- A neutral boundary for composition of maps whose constant laws compute.
-- The nontrivial path between refl-composition and refl is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)

module Construction {ℓX ℓA ℓB ℓC : Level}
  {X : Type ℓX} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (unit : X → A) (f : A → B) (g : B → C) where

  first : NormalizedMap unit (λ x → f (unit x))
  first = f , λ x → refl

  second : NormalizedMap (λ x → f (unit x)) (λ x → g (f (unit x)))
  second = g , λ x → refl

  composite : NormalizedMap unit (λ x → g (f (unit x)))
  composite = (λ s → g (f s)) , λ x → refl

  comparison : composeNormalized unit (λ x → f (unit x))
    (λ x → g (f (unit x))) first second ≡ composite
  comparison i = (λ s → g (f s)) , (λ x → sym (lUnit refl) i)
