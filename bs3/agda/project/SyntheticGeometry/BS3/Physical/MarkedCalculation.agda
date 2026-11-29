{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MarkedCalculation where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

-- A small public view keeps large finite module namespaces out of
-- consumers; it contains the same maps and their full marked comparison.
record Calculation {ℓI ℓX ℓY : Level} {I : Type ℓI} {X : Type ℓX} {Y : Type ℓY}
  (src : I → X) (dst : I → Y) : Type (ℓ-max ℓI (ℓ-max ℓX ℓY)) where
  constructor calculate
  field
    old final : M.Maps src dst
    comparison : M.Compare old final
