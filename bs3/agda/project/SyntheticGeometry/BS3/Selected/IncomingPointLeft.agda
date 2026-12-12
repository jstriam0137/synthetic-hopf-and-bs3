{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingPointLeft where

open import Cubical.Foundations.Prelude
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctorPair using (saturatePointValue)
import SyntheticGeometry.BS3.Selected.IncomingPointModel as Model

module Radial {ℓ₀ ℓ₁ ℓ₂ : Level} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) (x : X) where
  module D = Model.Model.D f g x
  radial : I → I → I → Z
  radial r s t = saturatePointValue x (f x) (g (f x)) r (D.literal-left s t)
