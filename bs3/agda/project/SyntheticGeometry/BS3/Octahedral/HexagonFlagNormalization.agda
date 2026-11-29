{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonFlagNormalization where

-- Exact signed semicircle calibration of the existing flagged hexagon
-- chart, with the pole coordinate obtained by the original orientation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Reading
import SyntheticGeometry.BS3.Physical.InverseHalfWalkReading as InverseReading
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
import SyntheticGeometry.BS3.Polar.MixedCompressionCoordinates as MC
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as HC
import SyntheticGeometry.BS3.Octahedral.FlagHexagonArc as Arc
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk as Half
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy as M
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedSubdivision as MS
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as RawEquator
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as ET
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor as A
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as P

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Sign = Signs U i
  Pole = Poles U d
  module Walk = Arc.Marked U i d using (normal; negative; compression; positive-end; negative-end;
    half; model-half; half-reading; module Model; module Compression)
  module Chart = HC.Marked U i d using (flagged-equator; normal; subdivision; module Compression)
  module Coordinates = MC.Coordinates (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) using (literal; inverse-reading; module At)
  module Coloring = Coordinates.At Chart.normal using (compression-reading)
  module Motion = M.Chart (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (signs-locally U)
    using (raw; raw-reflection; subdivision; module Motion; module Transfer)
  Raw : Type
  Raw = Walk.Model.Polygon
  Equator : Type
  Equator = P.diagonal-equator U d
  sub : Raw → Equator
  sub = Motion.subdivision Motion.Motion.origin-parameters .fst
  a : Equator → Equator
  a = A.diagonal-equator-reflection U d .fst
  subdivision-route : (x : Raw) → sub x ≡ Chart.subdivision .fst (Coordinates.literal x)
  subdivision-route x = MS.subdivision-readback (Axes U) Pole (Signs U)
      (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) x
    ∙ cong (RawEquator.Chart.subdivision (Axes U) Pole (Signs U)
        (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) .fst)
      (Coordinates.inverse-reading x)
    ∙ sym (ET.diagonal-subdivision-readback U d (Coordinates.literal x))
  abstract
    inverse-subdivision : (x : Raw)
      → invEq Chart.flagged-equator (sub x) ≡ Walk.compression .fst x
    inverse-subdivision x = cong (invEq Chart.flagged-equator) (subdivision-route x)
      ∙ HC.Marked.inverse-subdivision U i d (Coordinates.literal x)
      ∙ sym (Coloring.compression-reading x)
    inverse-subdivision-computes : (x : Raw)
      → inverse-subdivision x ≡ cong (invEq Chart.flagged-equator) (subdivision-route x)
        ∙ HC.Marked.inverse-subdivision U i d (Coordinates.literal x)
        ∙ sym (Coloring.compression-reading x)
    inverse-subdivision-computes x = refl
  node : Raw
  node = G.vertex (inl Walk.normal)
  negative-node : Raw
  negative-node = G.vertex (inl Walk.negative)
  north-reading : invEq Chart.flagged-equator (sub node) ≡ J.inl true
  north-reading = inverse-subdivision node ∙ Walk.positive-end
  south-reading : invEq Chart.flagged-equator (sub negative-node) ≡ J.inl false
  south-reading = inverse-subdivision negative-node ∙ Walk.negative-end
  module Inverse = Reading.Inverse (invEquiv Chart.flagged-equator) using (point; reading)
  north-from : sub node ≡ Chart.flagged-equator .fst (J.inl true)
  north-from = Inverse.point north-reading
  south-from : sub negative-node ≡ Chart.flagged-equator .fst (J.inl false)
  south-from = Inverse.point south-reading
  raw-reflection : subst Motion.raw Motion.Motion.signed-loop node ≡ negative-node
  raw-reflection = Motion.raw-reflection node
  seam : a (sub node) ≡ sub (subst Motion.raw Motion.Motion.signed-loop node)
  seam = substCommSlice Motion.raw Motion.Motion.equator
    (λ p → Motion.subdivision p .fst) Motion.Motion.signed-loop node
  raw-south : a (sub node) ≡ sub negative-node
  raw-south = seam ∙ cong sub raw-reflection
  south : a (Chart.flagged-equator .fst (J.inl true)) ≡ Chart.flagged-equator .fst (J.inl false)
  south = (cong a (sym north-from) ∙ raw-south) ∙ south-from

  module Signed (s : Pole) where
    module H = Half.Marked U d s using (halfwalk; raw-halfwalk; raw-halfwalk-vertex)
    module Transfer = Motion.Transfer H.raw-halfwalk using (halfwalk-at)
    abstract
      raw-halves : H.halfwalk (sub node) ∙ raw-south ≡ cong sub (Walk.half s)
      raw-halves = cong (_∙ raw-south)
        (Transfer.halfwalk-at node ∙ cong (_∙ sym seam)
          (cong (cong sub) (H.raw-halfwalk-vertex (inl Walk.normal))
            ∙ cong-∙ sub (Walk.half s) (sym raw-reflection)))
        ∙ Reading.cancel-two (cong sub (Walk.half s)) (cong sub raw-reflection) seam
    abstract
      normalized-half : (sym north-reading ∙ cong (invEq Chart.flagged-equator) (cong sub (Walk.half s))) ∙ south-reading
        ≡ Walk.model-half s
      normalized-half = sym (Reading.normalized-reading
          (invEq Chart.flagged-equator ∘ sub) (Walk.compression .fst) (λ z → z)
          inverse-subdivision (Walk.half s) Walk.positive-end Walk.negative-end
          north-reading south-reading refl refl)
        ∙ Walk.half-reading s
    abstract
      halves : H.halfwalk (Chart.flagged-equator .fst (J.inl true)) ∙ south
        ≡ cong (Chart.flagged-equator .fst) (Walk.model-half s)
      halves = InverseReading.Reading.half (invEquiv Chart.flagged-equator)
        a H.halfwalk north-reading south-reading raw-south (cong sub (Walk.half s))
        (Walk.model-half s) raw-halves normalized-half
  flagged-halves : (s : Pole)
    → Half.Marked.halfwalk U d s (Chart.flagged-equator .fst (J.inl true)) ∙ south
      ≡ cong (Chart.flagged-equator .fst) (Walk.model-half s)
  flagged-halves s = Signed.halves s

  pole-coordinate : Pole ≃ Sign
  pole-coordinate = invEquiv (orientation-at-vertex U d i)
  pole-join : J.join Bool Pole ≃ J.join Bool Sign
  pole-join = Join.map-equiv (idEquiv Bool) pole-coordinate
  diagonal-flag-equator : J.join Bool Pole ≃ Equator
  diagonal-flag-equator = compEquiv pole-join Chart.flagged-equator
  at-normal : (b : Bool) → diagonal-flag-equator .fst (J.inl b) ≡ Chart.flagged-equator .fst (J.inl b)
  at-normal b = refl
  pole-swap : Pole → Pole
  pole-swap = Two.Swap.flip Pole (poles-locally U d)
  halves : (s : Pole)
    → Half.Marked.halfwalk U d s (diagonal-flag-equator .fst (J.inl true)) ∙ south
      ≡ cong (diagonal-flag-equator .fst) (J.push true (pole-swap s) ∙ sym (J.push false (pole-swap s)))
  halves s = flagged-halves s ∙ sym (cong (cong (Chart.flagged-equator .fst))
    (cong-∙ (pole-join .fst) (J.push true (pole-swap s)) (sym (J.push false (pole-swap s)))))
