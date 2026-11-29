{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPolygonOrientation where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as DI
import SyntheticGeometry.BS3.Cellular.PolygonWalk as Walk
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as O
import SyntheticGeometry.BS3.Octahedral.DiagonalOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction as I
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-discrete)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Normalize = I.Coordinated O.Property F.standard

-- The equivalence evidence is transported over fibrant univalence.  The
-- incidence maps themselves remain the literal functions on actual flags.
module Marked (U : Base) (d : Diagonals U) (p : Poles U d) where
  side-of : (j : Axes U) → Signs U j → Poles U d
  side-of j = fst (orientation-at-vertex U d j)
  cycle : Axes U → Axes U
  cycle = W.axis-cycle U (fst p)
  module Incidence = O.Mixed (Axes U) (Poles U d) (Signs U) side-of
    (two-discrete (poles-locally U d)) cycle
  open Incidence public using (Corner; Face; Dart; corner; face; bit; corner-map; face-map)
  module Model = Incidence.Model

  abstract
    incidence-is-equiv : isEquiv corner-map × isEquiv face-map
    incidence-is-equiv = Normalize.merely O.property-prop (Signs U)
      (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
      (two-discrete (poles-locally U d)) cycle
      (W.Marked.cycle-free U (fst p)) (W.Marked.cycle-three U (fst p))

  module Directed = DI.Oriented Corner Face Dart corner face bit
    (fst incidence-is-equiv) (snd incidence-is-equiv)
  open Directed public using (Node)
  module Mixed where
    equivalence : M.Compare.Raw.Polygon (Axes U) (Poles U d) (Signs U)
      (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
      (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
      (two-discrete (poles-locally U d)) side-of ≃ Model.Polygon
    equivalence = M.Compare.equivalence (Axes U) (Poles U d) (Signs U)
      (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
      (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
      (two-discrete (poles-locally U d)) side-of

  hexagon-outgoing : Node ≃ Dart
  hexagon-outgoing = Directed.outgoing-equiv
  hexagon-directed : Walk.Walk.Polygon Node Directed.next ≃ Model.Polygon
  hexagon-directed = Directed.directed-chart

  abstract
    directed-equator : Walk.Walk.Polygon Node Directed.next ≃ DP.diagonal-equator U d
    directed-equator = compEquiv hexagon-directed
      (compEquiv (invEquiv Mixed.equivalence) (E.diagonal-subdivision U d))
