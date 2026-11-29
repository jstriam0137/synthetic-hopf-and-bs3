{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTourNegative where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; isSet⊎)
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Cellular.PolygonWeights as Weight
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.DiagonalTourData as D
import SyntheticGeometry.BS3.Octahedral.DiagonalTourSigns as S
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles)

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  open Core.Marked U d s using (Corner; Face; Dart; module Model; module C; set-corner; set-face)
  open D.Marked U d s using (q; flag-bit; discrete-corner; negative-corner; negative-face)
  module Other = Core.Marked U d q using (module Directed; module Opposite; period; set-corner; set-face)
  module At (x : Corner) where
    open D.Marked.At U d s x using (weight; negative)
    abstract
      second-count : cong (Weight.collapse {D = C.incidence-diagram} weight) negative ≡ refl
      second-count = Core.Marked.Weights.corrected-weight U d q weight 6 (inl x)
        (Other.Opposite.h (inl x)) (Other.period (inl x))
        ∙ Count.Count.Negative.misses Corner Face Dart Model.corner Model.face flag-bit Other.Directed.outgoing-equiv
          Other.Directed.outgoing-corner Other.Directed.outgoing-side (isSet⊎ Other.set-corner Other.set-face) x discrete-corner
          negative-corner negative-face 3 x (S.Marked.no-return U d q x)
