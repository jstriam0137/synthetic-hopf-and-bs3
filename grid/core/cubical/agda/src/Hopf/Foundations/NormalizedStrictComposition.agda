{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedStrictComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)

abstract
  postcomposeAsComposition : ∀ {ℓX ℓS ℓB ℓD} {X : Type ℓX} {S : Type ℓS}
    {B : Type ℓB} {D : Type ℓD} (unit : X → S) (constant : X → B)
    (post : B → D) (first : NormalizedMap unit constant) →
    postcomposeNormalized unit constant post first
    ≡ composeNormalized unit constant (λ x → post (constant x)) first
        (post , λ x → refl)
  postcomposeAsComposition unit constant post first i =
    (λ s → post (fst first s)) , λ x → lUnit (cong post (snd first x)) i
