{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisNormalChartLaw where

-- Full anchored law at the original two physical normal vertices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.SignedFlags as Flags
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Polar.EndpointCalibration as Calibration
import SyntheticGeometry.BS3.Polar.EquatorialEndpointSquare as EndpointSquare
import SyntheticGeometry.BS3.Polar.MarkedCocycle as Cocycle
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; axes-set)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set; vertices-set)
import SyntheticGeometry.BS3.Octahedral.AxisFlagNormalCocycle as Endpoint
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.AxisPolar as Cap
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Signed
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as Chart
import SyntheticGeometry.BS3.Octahedral.FlagNormalEndpoints as Endpoints
import SyntheticGeometry.BS3.Octahedral.SquareFlagNormalization as Normalization

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module E = Endpoint.Marked U i d using (zero; zero-flipped; zero-end; delta; south-reading; module V)
  module N = Normalization.Marked U i d using (a; south)
  module C = Chart.Marked U i d using (equivalence; at-normal)
  module R = Read.Coordinates U i using (equatorial)
  module A = Signed.Signed (Axes U) (Signs U) (signs-locally U) using (antipode-vertex)
  module Ends = Endpoints.Marked U i d
    using (normal-point; flips-normal; reflection-normal; reflection-normal-computes)

  src : Bool → FlagFamily U
  src = Ends.normal-point
  move : Signed.reflection U .fst (src true) ≡ src false
  move = Ends.reflection-normal true
  cap : FlagFamily U → J.join (Signs U i) (Cap.axis-equator U i)
  cap = Cap.coordinate-poles U i .fst
  post : J.join (Signs U i) (Cap.axis-equator U i) → J.join (Signs U i) (Cap.axis-equator U i)
  post = J.join→ (polar-swap (Signs U i , signs-locally U i) .fst) N.a
  comm : (x : FlagFamily U) → cap (Signed.reflection U .fst x) ≡ post (cap x)
  comm = Antipode.coordinate-equivariant U i

  private
    vertex : Flags.Incidence.Vertex (Axes U) (Signs U) → FlagFamily U
    vertex = P.realization-vertex {P = F.Signed.presentation (Axes U) (Signs U)}
    source-end : vertex (E.zero-flipped .fst) ≡ src false
    source-end = cong (vertex ∘ fst) E.zero-end
    source-move : Signed.reflection U .fst (src true) ≡ src false
    source-move = A.antipode-vertex (E.zero true .fst) ∙ source-end
    move-reading : source-move ≡ move
    move-reading = (λ t → A.antipode-vertex (E.zero true .fst) ∙ cong vertex
        (vertices-set (axes-set U) (λ j → two-set (signs-locally U j)) _ _
          (cong fst E.zero-end) (Ends.flips-normal true) t))
      ∙ sym (Ends.reflection-normal-computes true)
    alpha : cap (src true) ≡ J.inr (G.vertex (E.zero true))
    alpha = R.equatorial (E.zero true)
    beta : cap (src false) ≡ J.inr (G.vertex (E.zero false))
    beta = R.equatorial (E.zero false)
    beta-flip : cap (vertex (E.zero-flipped .fst)) ≡ J.inr (G.vertex E.zero-flipped)
    beta-flip = R.equatorial E.zero-flipped
    tail : Path (Cap.axis-equator U i) (G.vertex E.zero-flipped) (G.vertex (E.zero false))
    tail = cong G.vertex E.zero-end

    raw-square : cong cap move ∙ beta ≡ comm (src true) ∙ (cong post alpha ∙ cong J.inr E.delta)
    raw-square = EndpointSquare.paste cap post move
      (A.antipode-vertex (E.zero true .fst)) source-end alpha beta-flip beta (comm (src true))
      (cong J.inr E.V.equator-path) (cong J.inr tail) (cong J.inr E.delta)
      move-reading E.V.square
      (EndpointSquare.natural (cap ∘ vertex ∘ fst) (J.inr ∘ G.vertex) R.equatorial E.zero-end)
      (sym (congFunct J.inr E.V.equator-path tail))

    marks-square : cong post (cong J.inr (C.at-normal true)) ∙ cong J.inr E.delta
      ≡ cong J.inr N.south ∙ cong J.inr (C.at-normal false)
    marks-square = EndpointSquare.map-square J.inr (cong N.a (C.at-normal true))
      E.delta N.south (C.at-normal false) E.south-reading

  positive : cap (src true) ≡ J.inr (C.equivalence .fst (J.inl true))
  positive = R.equatorial (E.zero true) ∙ sym (cong J.inr (C.at-normal true))
  physical-negative : cap (src false) ≡ J.inr (C.equivalence .fst (J.inl false))
  physical-negative = R.equatorial (E.zero false) ∙ sym (cong J.inr (C.at-normal false))
  negative : cap (src false) ≡ J.inr (N.a (C.equivalence .fst (J.inl true)))
  negative = physical-negative ∙ sym (cong J.inr N.south)

  abstract
    square : cong cap move ∙ negative ≡ comm (src true) ∙ cong post positive
    square = Cocycle.close-negative post (cong cap move) (comm (src true))
      positive physical-negative (cong J.inr N.south)
      (Calibration.rebase-square post (cong cap move) (comm (src true))
        alpha beta (cong J.inr E.delta) (cong J.inr (C.at-normal true))
        (cong J.inr (C.at-normal false)) (cong J.inr N.south) raw-square marks-square)
