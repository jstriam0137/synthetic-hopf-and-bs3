{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalCanonicalMarks where

-- Change only the propositional consensus proof in the positive zero
-- node, retaining the full cap mark and anchored antipodal square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.SignedFlags as Flags
import SyntheticGeometry.BS3.Physical.InversePointReading as Point
import SyntheticGeometry.BS3.Physical.EndpointChange as Change
import SyntheticGeometry.BS3.Octahedral.DiagonalFlagNormalCocycle as Law
import SyntheticGeometry.BS3.Octahedral.HexagonNormalCoordinates as Coordinates
import SyntheticGeometry.BS3.Octahedral.HexagonFlagNormalization as Normalization
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as Chart
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as Cap
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; axes-set)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set; vertices-set)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module C = Law.Marked U i d using (src; move; cap; post; comm; at-normal; positive; physical-negative; negative; square)
  module Nodes = Coordinates.Marked U i d using (zero; canonical-zero; zero-start)
  module N = Normalization.Marked U i d using (diagonal-flag-equator; a)
  module R = Read.Coordinates U d using (equatorial)
  open C public using (src; move; cap; post; comm; physical-negative; negative)

  zero = Nodes.canonical-zero
  start : Path (Cap.diagonal-equator U d) (G.vertex (Nodes.zero true)) (G.vertex (zero true))
  start = cong G.vertex Nodes.zero-start
  at-normal : (b : Bool) → N.diagonal-flag-equator .fst (J.inl b) ≡ G.vertex (zero b)
  at-normal true = C.at-normal true ∙ start
  at-normal false = C.at-normal false
  positive : cap (src true) ≡ J.inr (N.diagonal-flag-equator .fst (J.inl true))
  positive = R.equatorial (zero true) ∙ sym (cong J.inr (at-normal true))
  private
    vertex : Flags.Incidence.Vertex (Axes U) (Signs U) → FlagFamily U
    vertex = P.realization-vertex {P = F.Signed.presentation (Axes U) (Signs U)}
  abstract
    source-start : cong (vertex ∘ fst) Nodes.zero-start ≡ refl
    source-start t = cong vertex
      (vertices-set (axes-set U) (λ j → two-set (signs-locally U j)) _ _
        (cong fst Nodes.zero-start) refl t)
  abstract
    read-start : R.equatorial (Nodes.zero true) ∙ cong J.inr start ≡ R.equatorial (zero true)
    read-start = Change.reading (cap ∘ vertex ∘ fst) (J.inr ∘ G.vertex) R.equatorial
      Nodes.zero-start refl (λ t → cong cap (source-start t))
      ∙ sym (lUnit (R.equatorial (zero true)))
  abstract
    positive-reading : C.positive ≡ positive
    positive-reading = Point.mapped-change-node J.inr
      (R.equatorial (Nodes.zero true)) (R.equatorial (zero true)) (C.at-normal true) start read-start
  abstract
    square : cong cap move ∙ negative ≡ comm (src true) ∙ cong post positive
    square = C.square ∙ (λ t → comm (src true) ∙ cong post (positive-reading t))

  normal-image : (b : Bool)
    → invEq (Chart.Marked.flagged-equator U i d) (G.vertex (zero b)) ≡ J.inl b
  normal-image b = cong (invEq (Chart.Marked.flagged-equator U i d)) (sym (at-normal b))
    ∙ retEq (Chart.Marked.flagged-equator U i d) (J.inl b)
