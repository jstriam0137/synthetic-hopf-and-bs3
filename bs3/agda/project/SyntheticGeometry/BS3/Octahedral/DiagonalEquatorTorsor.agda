{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP

module Coordinates (U : Base) (d : Diagonals U) =
  E.Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)
      using (module Model; subdivision; subdivision-vertex; subdivision-readback; subdivision-vertex-readback)

abstract
  diagonal-subdivision : (U : Base) (d : Diagonals U)
    → Coordinates.Model.Polygon U d ≃ DP.diagonal-equator U d
  diagonal-subdivision U d = Coordinates.subdivision U d

  diagonal-subdivision-readback : (U : Base) (d : Diagonals U)
    (x : Coordinates.Model.Polygon U d)
    → diagonal-subdivision U d .fst x ≡ Coordinates.subdivision U d .fst x
  diagonal-subdivision-readback U d x = refl
