{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalFlagNormalCocycle where

-- The original diagonal chart and signed halfwalk at the two actual
-- physical normal vertices, with their entire antipodal square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.SignedFlags as Flags
import SyntheticGeometry.BS3.Polar.EndpointCalibration as Calibration
import SyntheticGeometry.BS3.Polar.EquatorialEndpointSquare as EndpointSquare
import SyntheticGeometry.BS3.Polar.MarkedCocycle as Cocycle
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as Cap
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor as Anti
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorialMark as Mark
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedEquatorReadback as Vertex
import SyntheticGeometry.BS3.Octahedral.DiagonalNormalTransport as Transport
import SyntheticGeometry.BS3.Octahedral.HexagonFlagNormalization as Normalization
import SyntheticGeometry.BS3.Octahedral.HexagonNormalCoordinates as Coordinates
import SyntheticGeometry.BS3.Octahedral.FlagNormalEndpoints as Endpoints
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Signed
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; axes-set)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set; vertices-set)

private
  extend-right : ∀ {ℓ} {X : Type ℓ} {x y z w v : X}
    (p : x ≡ y) (q : y ≡ z) (r : x ≡ w) (s : w ≡ z) (t : z ≡ v)
    → p ∙ q ≡ r ∙ s → p ∙ (q ∙ t) ≡ r ∙ (s ∙ t)
  extend-right p q r s t h = assoc p q t ∙ cong (_∙ t) h ∙ sym (assoc r s t)

  change-twist : ∀ {ℓ} {X : Type ℓ} {x y z w : X}
    (p : x ≡ y) (q : y ≡ z) (r s : x ≡ w) (t : w ≡ z)
    → p ∙ q ≡ r ∙ t → r ≡ s → p ∙ q ≡ s ∙ t
  change-twist p q r s t square same = square ∙ cong (_∙ t) same

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Pole = Poles U d
  Equator = Cap.diagonal-equator U d
  module N = Normalization.Marked U i d
    using (a; sub; node; negative-node; north-from; south-from; raw-south; south; diagonal-flag-equator)
  module C = Coordinates.Marked U i d
    using (mixed-normal; mixed-negative; zero; zero-flipped; zero-end; raw-node; raw-flipped)
  open C public using (zero; zero-flipped; zero-end; raw-node; raw-flipped)
  module R = Read.Coordinates U d using (equatorial)
  module A = Signed.Signed (Axes U) (Signs U) (signs-locally U)
    using (antipode-vertex)
  module Ends = Endpoints.Marked U i d
    using (normal-point; flips-normal; reflection-normal; reflection-normal-computes)
  module Raw = Transport.Chart.At (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (signs-locally U) C.mixed-normal
    using (square; module Point)
  module V = Raw.Point
    using (equator-path; square)

  sigma-positive : N.sub N.node ≡ G.vertex (zero true)
  sigma-positive = Vertex.Chart.vertex (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (inl C.mixed-normal)
  sigma-negative : N.sub N.negative-node ≡ G.vertex zero-flipped
  sigma-negative = Vertex.Chart.vertex (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (inl C.mixed-negative)
  tail : Path Equator (G.vertex zero-flipped) (G.vertex (zero false))
  tail = cong G.vertex zero-end
  delta : N.a (G.vertex (zero true)) ≡ G.vertex (zero false)
  delta = V.equator-path ∙ tail
  at-normal : (b : Bool) → N.diagonal-flag-equator .fst (J.inl b) ≡ G.vertex (zero b)
  at-normal true = sym N.north-from ∙ sigma-positive
  at-normal false = sym N.south-from ∙ (sigma-negative ∙ tail)

  abstract
    raw-reading : N.raw-south ∙ sigma-negative
      ≡ cong N.a sigma-positive ∙ V.equator-path
    raw-reading = Raw.square
  abstract
    raw-south-reading : N.raw-south ∙ (sigma-negative ∙ tail)
      ≡ cong N.a sigma-positive ∙ delta
    raw-south-reading = extend-right N.raw-south sigma-negative (cong N.a sigma-positive)
      V.equator-path tail raw-reading
  abstract
    south-reading : cong N.a (at-normal true) ∙ delta ≡ N.south ∙ at-normal false
    south-reading = Calibration.move-square N.a (sym N.north-from) (sym N.south-from)
      sigma-positive (sigma-negative ∙ tail) N.raw-south delta
      (at-normal true) (at-normal false) refl refl raw-south-reading

  src : Bool → FlagFamily U
  src = Ends.normal-point
  move : Signed.reflection U .fst (src true) ≡ src false
  move = Ends.reflection-normal true
  cap : FlagFamily U → J.join Pole Equator
  cap = Cap.diagonal-poles U d .fst
  post : J.join Pole Equator → J.join Pole Equator
  post = J.join→ (polar-swap (Pole , poles-locally U d) .fst) N.a
  comm : (x : FlagFamily U) → cap (Signed.reflection U .fst x) ≡ post (cap x)
  comm = Anti.diagonal-equivariant U d
  private
    vertex : Flags.Incidence.Vertex (Axes U) (Signs U) → FlagFamily U
    vertex = P.realization-vertex {P = F.Signed.presentation (Axes U) (Signs U)}
    source-end : vertex (zero-flipped .fst) ≡ src false
    source-end = cong (vertex ∘ fst) zero-end
    source-move : Signed.reflection U .fst (src true) ≡ src false
    source-move = A.antipode-vertex (zero true .fst) ∙ source-end
    alpha : cap (src true) ≡ J.inr (G.vertex (zero true))
    alpha = R.equatorial (zero true)
    beta : cap (src false) ≡ J.inr (G.vertex (zero false))
    beta = R.equatorial (zero false)
    beta-flip : cap (vertex (zero-flipped .fst)) ≡ J.inr (G.vertex zero-flipped)
    beta-flip = R.equatorial zero-flipped
  abstract
    move-reading : source-move ≡ move
    move-reading = (λ t → A.antipode-vertex (zero true .fst) ∙ cong vertex
        (vertices-set (axes-set U) (λ j → two-set (signs-locally U j)) _ _
          (cong fst zero-end) (Ends.flips-normal true) t))
      ∙ sym (Ends.reflection-normal-computes true)
  abstract
    vertex-square : cong cap (A.antipode-vertex (zero true .fst)) ∙ beta-flip
      ≡ comm (src true) ∙ (cong post alpha ∙ cong J.inr V.equator-path)
    vertex-square = change-twist (cong cap (A.antipode-vertex (zero true .fst))) beta-flip
      (Anti.Coordinates.commutes U d (src true)) (comm (src true))
      (cong post alpha ∙ cong J.inr V.equator-path) V.square
      (sym (Anti.diagonal-equivariant-computes U d (src true)))
  abstract
    raw-square : cong cap move ∙ beta ≡ comm (src true) ∙ (cong post alpha ∙ cong J.inr delta)
    raw-square = EndpointSquare.paste cap post move
      (A.antipode-vertex (zero true .fst)) source-end alpha beta-flip beta (comm (src true))
      (cong J.inr V.equator-path) (cong J.inr tail) (cong J.inr delta)
      move-reading vertex-square
      (EndpointSquare.natural (cap ∘ vertex ∘ fst) (J.inr ∘ G.vertex) R.equatorial zero-end)
      (sym (congFunct J.inr V.equator-path tail))
  abstract
    marks-square : cong post (cong J.inr (at-normal true)) ∙ cong J.inr delta
      ≡ cong J.inr N.south ∙ cong J.inr (at-normal false)
    marks-square = EndpointSquare.map-square J.inr (cong N.a (at-normal true))
      delta N.south (at-normal false) south-reading

  positive : cap (src true) ≡ J.inr (N.diagonal-flag-equator .fst (J.inl true))
  positive = alpha ∙ sym (cong J.inr (at-normal true))
  physical-negative : cap (src false) ≡ J.inr (N.diagonal-flag-equator .fst (J.inl false))
  physical-negative = beta ∙ sym (cong J.inr (at-normal false))
  negative : cap (src false) ≡ J.inr (N.a (N.diagonal-flag-equator .fst (J.inl true)))
  negative = physical-negative ∙ sym (cong J.inr N.south)
  abstract
    square : cong cap move ∙ negative ≡ comm (src true) ∙ cong post positive
    square = Cocycle.close-negative post (cong cap move) (comm (src true))
      positive physical-negative (cong J.inr N.south)
      (Calibration.rebase-square post (cong cap move) (comm (src true))
        alpha beta (cong J.inr delta) (cong J.inr (at-normal true))
        (cong J.inr (at-normal false)) (cong J.inr N.south) raw-square marks-square)
