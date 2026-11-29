{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPolygonPeriod where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete→isSet)
import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction as I
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnProperty as P
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnFinite as F
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonOrientation as O
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as R
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-discrete)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Normalize = I.Coordinated P.Property F.standard

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open O.Marked U d s public
  module Reflection = R.WithSigns (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (poles-locally U d) (signs-locally U)
  axes-set : isSet (Axes U)
  axes-set = Discrete→isSet (shape-discrete (torsor-shape U))
  abstract
    hexagon-node-half : (x : Node) → P.iterate Directed.next 6 x ≡ Reflection.flip-node x
    hexagon-node-half = Normalize.merely P.property-prop (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) axes-set (poles-locally U d) (signs-locally U)
      (two-discrete (poles-locally U d)) cycle
      (W.Marked.cycle-free U (fst s)) (W.Marked.cycle-three U (fst s))
      (fst incidence-is-equiv) (snd incidence-is-equiv)
