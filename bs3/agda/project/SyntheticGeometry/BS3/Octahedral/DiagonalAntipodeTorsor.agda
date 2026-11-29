{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipode as A
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation

module Coordinates (U : Base) (d : Diagonals U) =
  A.Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (signs-locally U)
      using (equator-reflection; equator-involution; commutes)

diagonal-equator-reflection : (U : Base) (d : Diagonals U)
  → DP.diagonal-equator U d ≃ DP.diagonal-equator U d
diagonal-equator-reflection U d = Coordinates.equator-reflection U d

abstract
  diagonal-equivariant : (U : Base) (d : Diagonals U) (x : FlagFamily U)
    → fst (DP.diagonal-poles U d) (fst (Anti.reflection U) x)
      ≡ J.join→ (Two.Swap.flip (Poles U d) (poles-locally U d)) (fst (diagonal-equator-reflection U d))
        (fst (DP.diagonal-poles U d) x)
  diagonal-equivariant U d = Coordinates.commutes U d

  diagonal-equivariant-computes : (U : Base) (d : Diagonals U) (x : FlagFamily U)
    → diagonal-equivariant U d x ≡ Coordinates.commutes U d x
  diagonal-equivariant-computes U d x = refl
