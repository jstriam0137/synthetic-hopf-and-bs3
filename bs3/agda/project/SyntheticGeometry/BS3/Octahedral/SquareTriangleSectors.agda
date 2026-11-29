{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors where

-- Literal normal vertices and their intrinsic reading, specialized only
-- after the generic dependent normal-bit calculation has been checked.
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as N
import SyntheticGeometry.BS3.Physical.NormalBits as Bits

module Marked (U : Base) (i : Axes U) (d : Diagonals U) =
  Bits.Coordinates (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) (N.Marked.sides U i d)
