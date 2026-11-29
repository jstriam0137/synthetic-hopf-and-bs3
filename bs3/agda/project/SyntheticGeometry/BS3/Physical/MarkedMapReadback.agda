{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MarkedMapReadback where

-- Replace an opaque retained map by its exact public readback, carrying
-- the whole marked endpoint equation through arbitrary postcomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

module Reading {ℓI ℓX ℓY ℓZ : Level}
  {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f g : X → Y) (same : (x : X) → f x ≡ g x)
  (src : I → X) (end : I → Y)
  (old : (v : I) → g (src v) ≡ end v)
  (current : (v : I) → f (src v) ≡ end v)
  (computes : (v : I) → current v ≡ same (src v) ∙ old v)
  (post : Y → Z) (target : I → Z) (tail : (v : I) → post (end v) ≡ target v) where
  retained literal : M.Maps src target
  retained = post ∘ f , λ v → cong post (current v) ∙ tail v
  literal = post ∘ g , λ v → cong post (old v) ∙ tail v
  abstract
    comparison : M.Compare retained literal
    comparison = (λ x → cong post (same x)) , λ v →
      assoc (cong post (same (src v))) (cong post (old v)) (tail v)
      ∙ cong (_∙ tail v) (sym (cong-∙ post (same (src v)) (old v)))
      ∙ cong (λ p → cong post p ∙ tail v) (sym (computes v))
