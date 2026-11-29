{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTourData where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; notnot)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Data.Unit using (tt*)
open import Cubical.Relation.Nullary using (Discrete; isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.SignedFlags as Signed
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Cellular.PolygonWeights as Weight
import SyntheticGeometry.BS3.Cellular.GraphTour as Tour
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.DiagonalTourSigns as S
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as Inc
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as Mixed
import SyntheticGeometry.BS3.Octahedral.DiagonalCircle as CircleShapes
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
open import SyntheticGeometry.BS3.TwoPointLabels
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision using (map-decision; counted-Π; others-counted)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open Core.Marked U d s using (Corner; Face; Dart; Node;
    module Directed; module Opposite; module C; module Model; set-corner; set-face; period)
  q : Poles U d
  q = S.Marked.opposite U d s
  module Other = Core.Marked U d q
    using (module Directed; module Opposite; period)
  module Positive = H.Marked U d s
    using (raw-halfwalk; raw-halfwalk-vertex; module Motion)
  module Negative = H.Marked U d q
    using (raw-halfwalk; raw-halfwalk-vertex)
  side-of : (j : Axes U) → Signs U j → Poles U d
  side-of j = fst (orientation-at-vertex U d j)
  flag-bit : Dart → Bool
  flag-bit = Inc.Mixed.bit (Axes U) (Poles U d) (Signs U) side-of
    (two-discrete (poles-locally U d)) (Turns.axis-cycle U (fst s))
  other-bit : Dart → Bool
  other-bit = Inc.Mixed.bit (Axes U) (Poles U d) (Signs U) side-of
    (two-discrete (poles-locally U d)) (Turns.axis-cycle U (fst q))
  labels-discrete : (m : Axes U) → Discrete ((j : Signed.OtherAxis (Axes U) m) → Signs U (fst j))
  labels-discrete m f g = map-decision funExt funExt⁻
    (counted-Π (others-counted (torsor-shape U) m) (λ j → f j ≡ g j)
      (λ j → two-set (signs-locally U (fst j)) (f j) (g j))
      (λ j → two-discrete (signs-locally U (fst j)) (f j) (g j)))
  discrete-corner : Discrete Corner
  discrete-corner = discreteΣProp (discreteΣ (shape-discrete (torsor-shape U)) labels-discrete)
    (λ _ → isProp¬ _)
  circle : PT.∥ S¹ ≃ Model.Polygon ∥₁
  circle = PT.map invEquiv (CircleShapes.mixed-circles (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d))
  unflip : (z : Dart) → flag-bit z ≡ not (other-bit z)
  unflip z = sym (notnot (flag-bit z)) ∙ cong not (sym (S.Marked.opposite-bit U d s z))
  negative-corner : (x : Corner) → flag-bit (Other.Directed.outgoing (inl x)) ≡ false
  negative-corner x = unflip (Other.Directed.outgoing (inl x)) ∙ cong not (Other.Directed.starts x)
  negative-face : (y : Face) → flag-bit (Other.Directed.outgoing (inr y)) ≡ true
  negative-face y = unflip (Other.Directed.outgoing (inr y)) ∙ cong not (Other.Directed.stops y)

  module At (x : Corner) where
    point : Model.Polygon
    point = G.vertex (inl x)
    weight : Dart → base ≡ base
    weight = Count.marked-dart Model.corner flag-bit x discrete-corner
    positive : Path Model.Polygon point (G.vertex (Opposite.h (inl x)))
    positive = Core.Marked.Weights.corrected-half U d s 6 (inl x) (Opposite.h (inl x)) (period (inl x))
    negative : Path Model.Polygon point (G.vertex (Opposite.h (inl x)))
    negative = Core.Marked.Weights.corrected-half U d q 6 (inl x) (Other.Opposite.h (inl x)) (Other.period (inl x))
    terminal : G.vertex (Opposite.h (inl x))
      ≡ subst Positive.Motion.raw Positive.Motion.Motion.signed-loop point
    terminal = sym (Positive.Motion.raw-reflection point)
    abstract
      first-count : cong (Weight.collapse {D = C.incidence-diagram} weight) positive ≡ loop
      first-count = Core.Marked.Weights.corrected-weight U d s weight 6 (inl x) (Opposite.h (inl x)) (period (inl x))
        ∙ Count.Count.Positive.once Corner Face Dart Model.corner Model.face flag-bit Directed.outgoing-equiv
          Directed.outgoing-corner Directed.outgoing-side (isSet⊎ set-corner set-face) x discrete-corner
          Directed.starts Directed.stops 2
          (fst (S.Marked.no-return U d s x) , fst (snd (S.Marked.no-return U d s x)) , tt*)
