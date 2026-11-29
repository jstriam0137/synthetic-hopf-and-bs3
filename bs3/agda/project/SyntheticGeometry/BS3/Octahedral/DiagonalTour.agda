{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTour where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import Cubical.HITs.S1.Properties as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphTour as Tour
import SyntheticGeometry.BS3.Octahedral.DiagonalTourData as D
import SyntheticGeometry.BS3.Octahedral.DiagonalTourNegative as N
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk as H
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles)

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open Core.Marked U d s using (Corner; module Model; module C; module Opposite)
  open D.Marked U d s using (q; circle)
  module Positive = H.Marked U d s using (raw-halfwalk; raw-halfwalk-vertex; module Motion)
  module Negative = H.Marked U d q using (raw-halfwalk; raw-halfwalk-vertex)
  module At (x : Corner) where
    open D.Marked.At U d s x using (point; weight; positive; negative; terminal; first-count)
    abstract
      counted : isEquiv (Circle.rec point ((positive ∙ terminal) ∙ sym (negative ∙ terminal)))
      counted = Tour.counted-tour C.incidence-diagram circle weight (inl x) (Opposite.h (inl x))
        (subst Positive.Motion.raw Positive.Motion.Motion.signed-loop point)
        positive negative terminal first-count (N.Marked.At.second-count U d s x)
      tour-is-equiv : isEquiv (Circle.rec point (Positive.raw-halfwalk point ∙ sym (Negative.raw-halfwalk point)))
      tour-is-equiv = subst (λ (p : Path Model.Polygon point point) → isEquiv (Circle.rec point p))
        (sym (cong₂ _∙_ (Positive.raw-halfwalk-vertex (inl x))
          (cong sym (Negative.raw-halfwalk-vertex (inl x))))) counted
