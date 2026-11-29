{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionDirectRadial where

-- Exact radial extension of the direct all-reflexive reflection cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import SyntheticGeometry.BS3.Selected.PointSaturation
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair

module Unit {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) (x : X) where
  radial : I → I → I → I → Z
  radial r i j k = saturatePointValue x (f x) (g (f x)) r
    (Pair.unit (g ∘ f) x i j k)

  one : (i j k : I) → radial i1 i j k ≡ Pair.unit (g ∘ f) x i j k
  one i j k = refl
  zero : (i j k : I) → radial i0 i j k ≡ g (f x)
  zero i j k = refl
