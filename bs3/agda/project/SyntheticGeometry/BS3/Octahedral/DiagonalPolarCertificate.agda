{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPolarCertificate where

-- The original diagonal polar chart has its actual anchored certificate.
-- The signed hexagon is normalized using the retained pole coordinate
-- and the two literal physical normal vertices.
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
import SyntheticGeometry.BS3.Polar.InverseChartRelabelling as Relabel
import SyntheticGeometry.BS3.Polar.MixedMarkedComparison as Mixed
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as Mark
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.Frames as Frames
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as Cap
import SyntheticGeometry.BS3.Octahedral.DiagonalPolarChart as Polar
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor as Antipode
import SyntheticGeometry.BS3.Octahedral.DiagonalCanonicalMarks as Law
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.HexagonFlagNormalization as Normalization
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as Compression
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module P = Polar.Marked U d using (T; Equator; reflection; arc; tour; polar-chart)
  module N = Normalization.Marked U i d using (diagonal-flag-equator; south; halves)
  module L = Law.Marked U i d
    using (src; move; zero; at-normal; positive; physical-negative; negative; square)
  module R = Read.Coordinates U d using (equatorial)
  module K = Agreement.Construction (Anti.reflection U .fst) L.src L.move (Frames.sphere-connected U)
    using (Maps; Certificate)
  module Canon = Canonical.Construction P.T (polar-swap P.T) using (normal; module From)
  module Normalize = Polygon.Chart P.T P.Equator P.reflection P.arc P.tour N.diagonal-flag-equator
    (polar-swap P.T) N.south N.halves (Anti.reflection U .fst) (Cap.diagonal-poles U d)
    (Antipode.diagonal-equivariant U d) L.src L.move (Frames.sphere-connected U)
    L.positive L.negative L.square using (certificate; normalize; module N)
  module S = SignedMarks.Construction P.reflection N.diagonal-flag-equator N.south (Cap.diagonal-poles U d)
    L.src L.positive L.physical-negative using (signed; physical; same)
  module I = Inverse.Construction N.diagonal-flag-equator (Cap.diagonal-poles U d) L.src
    (λ b → G.vertex (L.zero b)) (λ b → R.equatorial (L.zero b)) L.at-normal
    using (composed; literal; same)
  module Physical = Inverse.Construction (Compression.Marked.flagged-equator U i d)
    (Cap.diagonal-poles U d) L.src (λ b → G.vertex (L.zero b))
    (λ b → R.equatorial (L.zero b)) L.at-normal using (literal)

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

  sign-literal : Mark.Hom L.src (Mixed.raw-normal {A = P.T .fst} {U = Signs U i})
  sign-literal = Physical.literal

  literal-relabel : literal ≡ Mark.compose sign-literal (Mixed.relabel (orientation-at-vertex U d i))
  literal-relabel = Relabel.literal-relabel (orientation-at-vertex U d i)
    (Compression.Marked.flagged-equator U i d) (Cap.diagonal-poles U d) L.src
    (λ b → G.vertex (L.zero b)) (λ b → R.equatorial (L.zero b)) L.at-normal

  normalize-to-sign-literal : K.Certificate.marked certificate
    ≡ Canon.From.marked L.src (Mark.compose sign-literal (Mixed.relabel (orientation-at-vertex U d i)))
  normalize-to-sign-literal = normalize-to-literal ∙ cong (Canon.From.marked L.src) literal-relabel
