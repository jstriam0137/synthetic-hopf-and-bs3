{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTourSigns where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction as I
import SyntheticGeometry.BS3.Octahedral.DiagonalTourProperty as P
import SyntheticGeometry.BS3.Octahedral.DiagonalTourFinite as F
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonOrientation as O
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as Inc
import SyntheticGeometry.BS3.Octahedral.DiagonalPoleReverse as R
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-discrete)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Normalize = I.Coordinated P.Property F.standard

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open R.Marked U d s public using (opposite; pole-apart; inverse-axis)
  side-of : (j : Axes U) → Signs U j → Poles U d
  side-of j = fst (orientation-at-vertex U d j)
  module Incidence = Inc.Mixed (Axes U) (Poles U d) (Signs U) side-of
    (two-discrete (poles-locally U d)) (W.axis-cycle U (fst s))
  evidence : P.StepProperty (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (two-discrete (poles-locally U d)) (W.axis-cycle U (fst s))
  evidence = Normalize.merely P.property-prop (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (two-discrete (poles-locally U d))
    (W.axis-cycle U (fst s)) (W.Marked.cycle-free U (fst s)) (W.Marked.cycle-three U (fst s))
  module Steps = P.Incidence (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (two-discrete (poles-locally U d)) (W.axis-cycle U (fst s))
    (fst (O.Marked.incidence-is-equiv U d s)) (snd (O.Marked.incidence-is-equiv U d s))
  abstract
    no-return : (x : Incidence.Corner) → Count.Avoids Steps.advance x 3 (Steps.advance x)
    no-return = fst evidence (fst (O.Marked.incidence-is-equiv U d s)) (snd (O.Marked.incidence-is-equiv U d s))
    opposite-bit : (z : Incidence.Dart) → Inc.Mixed.bit (Axes U) (Poles U d) (Signs U)
      side-of (two-discrete (poles-locally U d)) (W.axis-cycle U (fst opposite)) z ≡ not (Incidence.bit z)
    opposite-bit z = cong (λ (next : Axes U → Axes U) → Inc.Mixed.bit (Axes U) (Poles U d) (Signs U)
        side-of (two-discrete (poles-locally U d)) next z) (funExt inverse-axis)
      ∙ snd evidence z
