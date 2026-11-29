{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionPastedRadialFunctorPair where

-- Exact radial extension of the prescribed pasted unit reflection cube.
open import Cubical.Foundations.Prelude
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctorPair
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Paste

module Unit {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) (x : X) where
  module P = Paste.Diagram f g (refl {x = x}) refl
  pasted = P.pasted-with (Pair.unit f x) (Pair.unit g (f x))

  radial : I → I → I → I → Z
  radial r i j k = saturatePointValue x (f x) (g (f x)) r (pasted i j k)

  one : (i j k : I) → radial i1 i j k ≡ pasted i j k
  one i j k = refl
  zero : (i j k : I) → radial i0 i j k ≡ g (f x)
  zero i j k = refl
