{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.MixedMarkedAgreement where

-- Equality of both exact mixed marked charts on the original signed
-- flag sphere.  The diagonal inverse reading is calibrated by its full
-- canonical halfwalk/normal-mark comparison, not by endpoint coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.FlagCoordinates as Flag
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
import SyntheticGeometry.BS3.Polar.MixedMarkedComparison as Mixed
import SyntheticGeometry.BS3.Polar.MixedMarkedAdapters as Adapter
import SyntheticGeometry.BS3.Polar.MixedReadingMarks as Reading
import SyntheticGeometry.BS3.Polar.InverseChartMarks as Inverse
import SyntheticGeometry.BS3.Physical.MarkedAgreementGlue as Glue
import SyntheticGeometry.BS3.Octahedral.AxisMarkedChart as Axis
import SyntheticGeometry.BS3.Octahedral.DiagonalMarkedChart as Diagonal
import SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing as Drawing
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as Normal
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as NC
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as HC
import SyntheticGeometry.BS3.Octahedral.AxisRimMarks as AZ
import SyntheticGeometry.BS3.Octahedral.HexagonNormalReading as DZ
import SyntheticGeometry.BS3.Octahedral.HexagonNormalChartReading as DR
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as AR
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback as DE
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module A = Axis.Marked U i d using (old; exact; comparison)
  module D = Diagonal.Marked U i d using (old; exact; comparison)
  module Common = Drawing.Marked U i d using (marked-agreement)
  module NormalPoint = Normal.Marked U i d using (normal-vertex)
  module Circle = NC.Marked U i d using (equivalence; at-normal)
  module Hexagon = HC.Marked U i d using (flagged-equator)
  module AxisZero = AZ.Marked U i d using (zero)
  module DiagonalZero = DZ.Marked U i d using (zero; normal-image)
  module Fixed = DR.Marked U i d using (at-normal; normal-image)
  module AxisPoint = AR.Coordinates U i using (equatorial)
  module DiagonalPoint = DE.Coordinates U d using (equatorial)
  src : Bool → FlagFamily U
  src = F.realization-vertex {P = Flag.Signed.presentation (Axes U) (Signs U)} ∘ NormalPoint.normal-vertex
  orientation : Signs U i ≃ Poles U d
  orientation = orientation-at-vertex U d i
  module Ax = Adapter.Axis Circle.equivalence (AP.coordinate-poles U i) src
    (G.vertex ∘ AxisZero.zero) (λ b → AxisPoint.equatorial (AxisZero.zero b)) Circle.at-normal orientation
    using (exact; adapter)
  module Di = Adapter.Diagonal Hexagon.flagged-equator (DP.diagonal-poles U d) src
    (G.vertex ∘ DiagonalZero.zero) (λ b → DiagonalPoint.equatorial (DiagonalZero.zero b)) Fixed.at-normal
    using (exact; adapter)
  module Changed = Reading.Construction Hexagon.flagged-equator (DP.diagonal-poles U d) src
    (G.vertex ∘ DiagonalZero.zero) (λ b → DiagonalPoint.equatorial (DiagonalZero.zero b)) Fixed.at-normal
    (Join.map-equiv (idEquiv Bool) (isoToEquiv (J.join-comm {A = Poles U d} {B = Signs U i})))
    using (exact; calibrate)
  module AxisInput = Inverse.Construction Circle.equivalence (AP.coordinate-poles U i) src
    (G.vertex ∘ AxisZero.zero) (λ b → AxisPoint.equatorial (AxisZero.zero b)) Circle.at-normal
    using (literal)
  module DiagonalInput = Inverse.Construction Hexagon.flagged-equator (DP.diagonal-poles U d) src
    (G.vertex ∘ DiagonalZero.zero) (λ b → DiagonalPoint.equatorial (DiagonalZero.zero b)) Fixed.at-normal
    using (literal)
  axis-literal : M.Hom src (Mixed.raw-normal {A = Signs U i} {U = Signs U i})
  axis-literal = AxisInput.literal
  diagonal-literal : M.Hom src (Mixed.raw-normal {A = Poles U d} {U = Signs U i})
  diagonal-literal = DiagonalInput.literal
  module Assemble = Glue.Charts src (J.inl {A = Bool} {B = J.join (Signs U i) (Poles U d)})
    using (underlying; calibrated)
  abstract
    axis-output : A.exact ≡ Assemble.underlying Ax.exact
    axis-output = refl
    diagonal-output : D.exact ≡ Assemble.underlying (Changed.exact DiagonalZero.normal-image)
    diagonal-output = refl
    comparison : M.compose axis-literal (Mixed.axis orientation)
      ≡ M.compose diagonal-literal (Mixed.diagonal {A = Poles U d} {U = Signs U i})
    comparison = Assemble.calibrated
      (M.compose axis-literal (Mixed.axis orientation))
      (M.compose diagonal-literal (Mixed.diagonal {A = Poles U d} {U = Signs U i}))
      Ax.exact Di.exact (Changed.exact DiagonalZero.normal-image)
      Ax.adapter Di.adapter (Changed.calibrate DiagonalZero.normal-image Fixed.normal-image)
      A.old D.old A.exact D.exact A.comparison Common.marked-agreement D.comparison
      axis-output diagonal-output
