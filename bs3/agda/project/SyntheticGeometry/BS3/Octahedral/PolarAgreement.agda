{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.PolarAgreement where

-- The actual axial and pole-corrected diagonal maps agree on every
-- common marked frame.  Both complete anchored certificates and both
-- physical marked drawings are produced by the original geometry.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Polar.Assembly as Assembly
import SyntheticGeometry.BS3.Polar.CalibratedAgreement as Calibrated
import SyntheticGeometry.BS3.Polar.MixedMarkedComparison as Mixed
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as Mark
import SyntheticGeometry.BS3.Octahedral.AxisPolarCertificate as Axis
import SyntheticGeometry.BS3.Octahedral.DiagonalPolarCertificate as Diagonal
import SyntheticGeometry.BS3.Octahedral.MixedMarkedAgreement as Physical
import SyntheticGeometry.BS3.Octahedral.FlagNormalEndpoints as Normal
import SyntheticGeometry.BS3.Octahedral.PolarMaps as Maps
import SyntheticGeometry.BS3.Octahedral.AxisPolarChart as AxisChart
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.Frames as Frames
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module A = Axis.Marked U i d using (certificate; literal; normalize-to-literal)
  module D = Diagonal.Marked U i d using (certificate; sign-literal; normalize-to-sign-literal)
  module N = Normal.Marked U i d using (normal-point; reflection-normal)
  module P = Physical.Marked U i d using (orientation; axis-literal; diagonal-literal; comparison)
  module K = Calibrated.Construction (Antipode.reflection U .fst)
    N.normal-point (N.reflection-normal true) (Frames.sphere-connected U)
    using (Maps; normalized-compare; module S)

  axis-normal : K.Maps
  axis-normal = Mixed.canonical (Signs U i , signs-locally U i) N.normal-point P.axis-literal
  diagonal-normal : K.Maps
  diagonal-normal = Mixed.canonical (Poles U d , poles-locally U d) N.normal-point
    (Mark.compose P.diagonal-literal (Mixed.relabel P.orientation))

  abstract
    marked-comparison : axis-normal ≡ K.S.switched diagonal-normal
    marked-comparison = Mixed.compare (Signs U i , signs-locally U i)
      (Poles U d , poles-locally U d) P.orientation N.normal-point
      P.axis-literal P.diagonal-literal P.comparison

    charts : (t : Frames.FramesAt U)
      → Assembly.chart-to-plane (AxisChart.axis-polar-chart U i) t
        ≡ Assembly.chart-to-plane (Maps.corrected-diagonal U d) t
    charts = K.normalized-compare A.certificate D.certificate axis-normal diagonal-normal
      A.normalize-to-literal D.normalize-to-sign-literal marked-comparison

agreement : Maps.Agreement
agreement = Maps.from-charts Marked.charts
