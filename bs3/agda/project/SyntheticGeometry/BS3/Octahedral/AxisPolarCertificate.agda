{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolarCertificate where

-- The actual axial chart has a full anchored certificate, normalized
-- to its original inverse normal chart with both literal endpoint marks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
import SyntheticGeometry.BS3.Polar.PolygonCertificate as Polygon
import SyntheticGeometry.BS3.Polar.CalibratedAgreement as Agreement
import SyntheticGeometry.BS3.Polar.CanonicalMarkedCharts as Canonical
import SyntheticGeometry.BS3.Polar.SignedSphereMarks as SignedMarks
import SyntheticGeometry.BS3.Polar.InverseChartMarks as Inverse
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as Mark
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.Frames as Frames
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.AxisPolar as Cap
import SyntheticGeometry.BS3.Octahedral.AxisPolarChart as Polar
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.AxisFlagNormalCocycle as Endpoint
import SyntheticGeometry.BS3.Octahedral.AxisNormalChartLaw as Law
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as Chart
import SyntheticGeometry.BS3.Octahedral.SquareFlagNormalization as Normalization

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module P = Polar.Marked U i using (T; Equator; reflection; arc; tour; polar-chart)
  module N = Normalization.Marked U i d using (south; halves)
  module C = Chart.Marked U i d using (equivalence; at-normal)
  module E = Endpoint.Marked U i d using (zero)
  module L = Law.Marked U i d using (src; move; positive; physical-negative; negative; square)
  module R = Read.Coordinates U i using (equatorial)
  module K = Agreement.Construction (Anti.reflection U .fst) L.src L.move (Frames.sphere-connected U)
    using (Maps; Certificate)
  module Canon = Canonical.Construction P.T (polar-swap P.T) using (normal; module From)
  module Normalize = Polygon.Chart P.T P.Equator P.reflection P.arc P.tour C.equivalence
    (polar-swap P.T) N.south N.halves (Anti.reflection U .fst) (Cap.coordinate-poles U i)
    (Antipode.coordinate-equivariant U i) L.src L.move (Frames.sphere-connected U)
    L.positive L.negative L.square using (certificate; normalize; module N)
  module S = SignedMarks.Construction P.reflection C.equivalence N.south (Cap.coordinate-poles U i)
    L.src L.positive L.physical-negative using (signed; physical; same)
  module I = Inverse.Construction C.equivalence (Cap.coordinate-poles U i) L.src
    (λ b → G.vertex (E.zero b)) (λ b → R.equatorial (E.zero b)) C.at-normal
    using (composed; literal; same)

  certificate : K.Certificate P.polar-chart
  certificate = Normalize.certificate

  literal : Mark.Hom L.src Canon.normal
  literal = I.literal

  private
    geometric-identification : Normalize.N.geometric ≡ S.signed
    geometric-identification t = Normalize.N.geometric .fst ,
      funExt {f = Normalize.N.geometric .snd} {g = S.signed .snd}
        (λ { true → refl ; false → refl }) t

    physical-identification : S.physical ≡ I.composed
    physical-identification t = S.physical .fst ,
      funExt {f = S.physical .snd} {g = I.composed .snd}
        (λ { true → refl ; false → refl }) t

  geometric-to-literal : Normalize.N.geometric ≡ literal
  geometric-to-literal = geometric-identification ∙ S.same ∙ physical-identification ∙ I.same

  normalize-to-literal : K.Certificate.marked certificate ≡ Canon.From.marked L.src literal
  normalize-to-literal = Normalize.normalize ∙ cong (Canon.From.marked L.src) geometric-to-literal
