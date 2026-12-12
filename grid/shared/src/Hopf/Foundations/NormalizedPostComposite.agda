{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedPostComposite where

-- Reuse the first map's already checked normalization. The middle
-- constant is a supplied neutral function, so elaboration does not
-- reconstruct it by reducing a large reader on every constant input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)

module Construction {ℓX ℓA ℓB ℓC : Level}
  {X : Type ℓX} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (unit : X → A) (middle : X → B) (g : B → C)
  (first : NormalizedMap unit middle) where

  second : NormalizedMap middle (λ x → g (middle x))
  second = g , λ x → refl

  post : NormalizedMap unit (λ x → g (middle x))
  post = (λ s → g (fst first s)) , (λ x → cong g (snd first x))

  abstract
    comparison : composeNormalized unit middle (λ x → g (middle x)) first second ≡ post
    comparison i = (λ s → g (fst first s)) ,
      (λ x → sym (lUnit (cong g (snd first x))) i)
