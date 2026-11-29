{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisTour where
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
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.AxisTourSigns as S
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisCircle as CircleShapes
open import SyntheticGeometry.BS3.TwoPointLabels
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete; others-inhabited)

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open Core.Marked U i s using (Corner; Side; Dart; Node; corner-of; flag-bit; square-outgoing;
    module Directed; module Opposite; module C; set-corner; set-side; period)
  q : Signs U i
  q = S.Marked.opposite U i s
  module Other = Core.Marked U i q
    using (square-outgoing; flag-bit; module Directed; module Opposite; period)
  module Positive = H.Marked U i s
    using (raw-halfwalk; raw-halfwalk-vertex; module Weights; module Motion)
  module Negative = H.Marked U i q
    using (raw-halfwalk; raw-halfwalk-vertex; module Weights)
  discrete-corner : Discrete Corner
  discrete-corner = discreteΣ
    (discreteΣProp (shape-discrete (torsor-shape U)) (λ _ → isProp¬ _))
    (λ j → two-discrete (signs-locally U (fst j)))
  circle : PT.∥ S¹ ≃ Core.Marked.Model.Polygon U i s ∥₁
  circle = PT.map invEquiv (CircleShapes.polygon-circles (Signs U) (torsor-shape U) (signs-locally U) i)
  unflip : (d : Dart) → flag-bit d ≡ not (Other.flag-bit d)
  unflip d = sym (notnot (flag-bit d)) ∙ cong not (sym (S.Marked.opposite-bit U i s d))
  negative-corner : (x : Corner) → flag-bit (fst Other.square-outgoing (inl x)) ≡ false
  negative-corner x = unflip (fst Other.square-outgoing (inl x)) ∙ cong not (Other.Directed.starts x)
  negative-side : (y : Side) → flag-bit (fst Other.square-outgoing (inr y)) ≡ true
  negative-side y = unflip (fst Other.square-outgoing (inr y)) ∙ cong not (Other.Directed.stops y)

  module At (x : Corner) where
    point : Core.Marked.Model.Polygon U i s
    point = G.vertex (inl x)
    weight : Dart → base ≡ base
    weight = Count.marked-dart corner-of flag-bit x discrete-corner
    positive : Path (Core.Marked.Model.Polygon U i s) (G.vertex (inl x)) (G.vertex (Opposite.h (inl x)))
    positive = Positive.Weights.corrected-half 4 (inl x) (Opposite.h (inl x)) (period (inl x))
    negative : Path (Core.Marked.Model.Polygon U i s) (G.vertex (inl x)) (G.vertex (Opposite.h (inl x)))
    negative = Negative.Weights.corrected-half 4 (inl x) (Other.Opposite.h (inl x)) (Other.period (inl x))
    terminal : G.vertex (Opposite.h (inl x))
      ≡ subst Positive.Motion.raw Positive.Motion.Anti.signed-loop (G.vertex (inl x))
    terminal = sym (Positive.Motion.raw-reflection (G.vertex (inl x)))
    abstract
      first-count : cong (Weight.collapse {D = C.incidence-diagram} weight) positive ≡ loop
      first-count = Positive.Weights.corrected-weight weight 4 (inl x) (Opposite.h (inl x)) (period (inl x))
        ∙ Count.Count.Positive.once Corner Side Dart corner-of fst flag-bit square-outgoing
          Directed.outgoing-corner Directed.outgoing-side (isSet⊎ set-corner set-side) x discrete-corner
          Directed.starts Directed.stops 1 (fst (S.Marked.no-return U i s x) , tt*)
      second-count : cong (Weight.collapse {D = C.incidence-diagram} weight) negative ≡ refl
      second-count = Negative.Weights.corrected-weight weight 4 (inl x) (Other.Opposite.h (inl x)) (Other.period (inl x))
        ∙ Count.Count.Negative.misses Corner Side Dart corner-of fst flag-bit Other.square-outgoing
          Other.Directed.outgoing-corner Other.Directed.outgoing-side (isSet⊎ set-corner set-side) x discrete-corner
          negative-corner negative-side 2 x (S.Marked.no-return U i q x)
      counted : isEquiv (Circle.rec (G.vertex (inl x)) ((positive ∙ terminal) ∙ sym (negative ∙ terminal)))
      counted = Tour.counted-tour C.incidence-diagram circle weight (inl x) (Opposite.h (inl x))
        (subst Positive.Motion.raw Positive.Motion.Anti.signed-loop (G.vertex (inl x)))
        positive negative terminal first-count second-count
    tour-is-equiv : isEquiv (Circle.rec (G.vertex (inl x))
      (Positive.raw-halfwalk (G.vertex (inl x)) ∙ sym (Negative.raw-halfwalk (G.vertex (inl x)))))
    tour-is-equiv = subst (λ (p : Path (Core.Marked.Model.Polygon U i s) point point) → isEquiv (Circle.rec point p))
      (sym (cong₂ _∙_ (Positive.raw-halfwalk-vertex (inl x))
        (cong sym (Negative.raw-halfwalk-vertex (inl x))))) counted
