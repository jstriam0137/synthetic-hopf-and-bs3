{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.Cellular.CapGluing as Graph
open import Cubical.Data.Sum using (isSet⊎)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Cellular.GraphFunctor as G
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy as Mono
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor as A
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open Core.Marked U d s
    using (module C; module Opposite; module Half; module Model; module Weights; module HalfCalibration; set-corner; set-face; period)
  module Motion = Mono.Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (signs-locally U)
    using (raw; reflect; raw-reflection; subdivision; module Motion)
  abstract
    raw-reflection : (y : Model.Polygon)
      → subst Motion.raw Motion.Motion.signed-loop y ≡ G.realize Half.Relabel.incidence y
    raw-reflection y = Motion.raw-reflection y ∙ G.relabel (isSet⊎ set-corner set-face)
      Motion.reflect Half.Relabel.incidence (λ _ → refl) (λ _ → refl) y

    raw-reflection-vertex : (x : Model.Node)
      → raw-reflection (Graph.vertex x) ≡ Motion.raw-reflection (Graph.vertex x)
    raw-reflection-vertex x = sym (rUnit (Motion.raw-reflection (Graph.vertex x)))

  raw-walk : (z : Opposite.Advance.Polygon)
    → fst C.directed-chart z ≡ subst Motion.raw Motion.Motion.signed-loop (fst C.directed-chart z)
  raw-walk z = cong (fst C.directed-chart) (Opposite.Advance.walk 6 z)
    ∙ Half.opposite z ∙ sym (raw-reflection (fst C.directed-chart z))
  module RawInduction = W.DependentEquivalence (λ y → y ≡ subst Motion.raw Motion.Motion.signed-loop y)
  abstract
    raw-halfwalk : (y : Model.Polygon) → y ≡ subst Motion.raw Motion.Motion.signed-loop y
    raw-halfwalk = RawInduction.induction C.directed-chart raw-walk
    raw-halfwalk-at : (z : Opposite.Advance.Polygon)
      → raw-halfwalk (fst C.directed-chart z) ≡ raw-walk z
    raw-halfwalk-at = RawInduction.beta C.directed-chart raw-walk

  abstract
    raw-halfwalk-vertex : (x : Model.Node)
      → raw-halfwalk (Graph.vertex x)
        ≡ Weights.corrected-half 6 x (Opposite.h x) (period x)
          ∙ sym (Motion.raw-reflection (Graph.vertex x))
    raw-halfwalk-vertex x = raw-halfwalk-at (Graph.vertex x)
      ∙ assoc (cong (fst C.directed-chart) (Opposite.Advance.walk 6 (Graph.vertex x)))
        (Half.opposite (Graph.vertex x)) (sym (raw-reflection (Graph.vertex x)))
      ∙ cong₂ _∙_ (HalfCalibration.corrected-vertex x) (cong sym (raw-reflection-vertex x))

  halfwalk : (y : DP.diagonal-equator U d) → y ≡ fst (A.diagonal-equator-reflection U d) y
  halfwalk = Mono.Chart.Transfer.halfwalk (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) (signs-locally U) raw-halfwalk
