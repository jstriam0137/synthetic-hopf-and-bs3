{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingPointModel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.IncomingTargetDiagram as Formula

module Model {ℓ₀ ℓ₁ ℓ₂ : Level} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) (x : X) where
  module D = Formula.Diagram f g (refl {x = x}) refl refl
    refl refl refl refl refl refl refl refl refl refl
    refl refl (rUnit refl) (rUnit refl) refl refl refl
