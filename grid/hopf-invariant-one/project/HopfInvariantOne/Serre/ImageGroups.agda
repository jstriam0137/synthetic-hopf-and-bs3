{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.ImageGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT

module ImageOf {ℓ : Level} (A B : AbGroup ℓ) (f : AbGroupHom A B) where
  private
    module Bg = AbGroupStr (B .snd)

  group : AbGroup ℓ
  group = Group→AbGroup (imGroup f)
    (λ x y → Σ≡Prop (λ _ → PT.squash₁) (Bg.+Comm (x .fst) (y .fst)))

  image≡ : {x y : group .fst} → x .fst ≡ y .fst → x ≡ y
  image≡ = Σ≡Prop (λ _ → PT.squash₁)

  image : A .fst → group .fst
  image x = f .fst x , PT.∣ x , refl ∣₁

  hom : AbGroupHom A group
  hom = image , makeIsGroupHom (λ x y → image≡ (IsGroupHom.pres· (f .snd) x y))

