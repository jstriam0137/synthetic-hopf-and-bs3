{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisHalfWalk where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.Cellular.CapGluing as Graph
import SyntheticGeometry.BS3.Cellular.HalfWalkCalibration as HC
open import Cubical.Data.Sum using (isSet⊎)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Cellular.GraphFunctor as G
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as Mono
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open Core.Marked U i s
    using (module C; module Opposite; module Half; module Model; set-corner; set-side; system; unique; corner-reflection; side-reflection; dart-reflection; period)
  module Motion = Mono.Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    using (raw; reflect; raw-reflection; subdivision; module Anti)
  abstract
    raw-reflection : (y : Model.Polygon)
      → subst Motion.raw Motion.Anti.signed-loop y ≡ G.realize Half.Relabel.incidence y
    raw-reflection y = Motion.raw-reflection y ∙ G.relabel (isSet⊎ set-corner set-side)
      Motion.reflect Half.Relabel.incidence (λ _ → refl) (λ _ → refl) y

    raw-reflection-vertex : (x : Model.Node)
      → raw-reflection (Graph.vertex x) ≡ Motion.raw-reflection (Graph.vertex x)
    raw-reflection-vertex x = sym (rUnit (Motion.raw-reflection (Graph.vertex x)))

  module Calibration = HC.Calibrate set-corner set-side system unique
    corner-reflection side-reflection dart-reflection (λ _ → refl) (λ _ → refl)
  module Weights = Calibration.Walk
  module HalfCalibration = Calibration.Period 4 period

  raw-walk : (z : Opposite.Advance.Polygon)
    → fst C.directed-chart z ≡ subst Motion.raw Motion.Anti.signed-loop (fst C.directed-chart z)
  raw-walk z = cong (fst C.directed-chart) (Opposite.Advance.walk 4 z)
    ∙ Half.opposite z ∙ sym (raw-reflection (fst C.directed-chart z))
  module RawInduction = W.DependentEquivalence (λ y → y ≡ subst Motion.raw Motion.Anti.signed-loop y)
  abstract
    raw-halfwalk : (y : Model.Polygon) → y ≡ subst Motion.raw Motion.Anti.signed-loop y
    raw-halfwalk = RawInduction.induction C.directed-chart raw-walk
    raw-halfwalk-at : (z : Opposite.Advance.Polygon)
      → raw-halfwalk (fst C.directed-chart z) ≡ raw-walk z
    raw-halfwalk-at = RawInduction.beta C.directed-chart raw-walk

  abstract
    raw-halfwalk-vertex : (x : Model.Node)
      → raw-halfwalk (Graph.vertex x)
        ≡ Weights.corrected-half 4 x (Opposite.h x) (period x)
          ∙ sym (Motion.raw-reflection (Graph.vertex x))
    raw-halfwalk-vertex x = raw-halfwalk-at (Graph.vertex x)
      ∙ assoc (cong (fst C.directed-chart) (Opposite.Advance.walk 4 (Graph.vertex x)))
        (Half.opposite (Graph.vertex x)) (sym (raw-reflection (Graph.vertex x)))
      ∙ cong₂ _∙_ (HalfCalibration.corrected-vertex x) (cong sym (raw-reflection-vertex x))

  halfwalk : (y : AP.axis-equator U i) → y ≡ fst (A.axis-equator-reflection U i) y
  halfwalk = Mono.Chart.Transfer.halfwalk (Axes U) (Signs U) i
    (torsor-shape U) (signs-locally U) raw-halfwalk
