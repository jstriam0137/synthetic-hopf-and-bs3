{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedConstantComposition where

-- Compare the complete normalization of a composite with the inverse
-- of its forward constant-preservation path. No normalization is dropped.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.OpaquePathComposition using (mapThen; mapThenEquation)

module Construction {ℓX ℓA ℓB ℓC : Level}
  {X : Type ℓX} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (unitA : X → A) (unitB : X → B) (unitC : X → C)
  (f : A → B) (g : B → C)
  (keepF : (x : X) → f (unitA x) ≡ unitB x)
  (keepG : (x : X) → g (unitB x) ≡ unitC x) where

  abstract
    normalization : (x : X) →
      sym (keepG x) ∙ cong g (sym (keepF x))
      ≡ sym (mapThen B C g (f (unitA x)) (unitB x) (unitC x) (keepF x) (keepG x))
    normalization x = sym (symDistr (cong g (keepF x)) (keepG x))
      ∙ cong sym (sym (mapThenEquation B C g (f (unitA x))
          (unitB x) (unitC x) (keepF x) (keepG x)))

    comparison : composeNormalized unitA unitB unitC
      (f , (λ x → sym (keepF x))) (g , (λ x → sym (keepG x)))
      ≡ ((λ s → g (f s)) , (λ x → sym
        (mapThen B C g (f (unitA x)) (unitB x) (unitC x) (keepF x) (keepG x))))
    comparison i = (λ s → g (f s)) , (λ x → normalization x i)
