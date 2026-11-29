{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonInverseReadback where

-- Exact inverse-chart readings through the mixed/consensus coordinate
-- change, with the same complete raw vertex route as the physical code.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.InverseVertexReading as Paths
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as Cap
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as ET
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedSubdivision as Sub
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedEquatorReadback as Vertex
import SyntheticGeometry.BS3.Polar.MixedCompressionCoordinates as C
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Pole = Poles U d
  module Chart = H.Marked U i d using (normal; flagged-equator; subdivision; on-graph; inverse-subdivision; corner-color)
  module Raw = ET.Coordinates.Model U d using (Node; Corner; Polygon; node)
  module Coordinates = C.Coordinates (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) using (literal; inverse-reading; module Compare; module Mixed)
  module Mixed = Coordinates.Mixed using (Node; Corner; Polygon)
  module Coloring = C.Coordinates.At (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) Chart.normal using (colors; compression-reading; module Compression)
  module Equator = E.Chart.Comparison (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)
    using (subdivision; subdivision-readback; subdivision-vertex; subdivision-vertex-readback; module Relabel; module Restriction)
  module Rest = Equator.Restriction using (equivalence; vertex-beta)
  module Reading = Vertex.Chart (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) using (subdivision; zero; vertex; vertex-computes)
  read : Cap.diagonal-equator U d → J.join Bool (Signs U i)
  read = invEq Chart.flagged-equator
  node-from : Mixed.Node → Raw.Node
  node-from = Coordinates.Compare.node-from
  raw-vertex-route : (v : Raw.Node)
    → Chart.subdivision .fst (G.vertex v) ≡ G.vertex (Raw.node v)
  raw-vertex-route v = (ET.diagonal-subdivision-readback U d (G.vertex v)
      ∙ Equator.subdivision-readback (G.vertex v))
    ∙ cong (Rest.equivalence .fst) (Equator.Relabel.vertex-beta v)
    ∙ Rest.vertex-beta (Raw.node v)
  raw-image : (v : Raw.Node) → read (G.vertex (Raw.node v)) ≡ Chart.on-graph (G.vertex v)
  raw-image v = cong read (sym (raw-vertex-route v)) ∙ Chart.inverse-subdivision (G.vertex v)
  route : (x : Mixed.Polygon)
    → Reading.subdivision .fst x ≡ Chart.subdivision .fst (Coordinates.literal x)
  route x = Sub.subdivision-readback (Axes U) Pole (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) x
    ∙ cong (Equator.subdivision .fst) (Coordinates.inverse-reading x)
    ∙ sym (ET.diagonal-subdivision-readback U d (Coordinates.literal x))
  mixed-inverse : (x : Mixed.Polygon)
    → read (Reading.subdivision .fst x) ≡ Coloring.Compression.compress x
  mixed-inverse x = cong read (route x) ∙ Chart.inverse-subdivision (Coordinates.literal x)
    ∙ sym (Coloring.compression-reading x)
  mixed-image : (v : Mixed.Node) → read (G.vertex (Reading.zero v)) ≡ Coloring.Compression.compress (G.vertex v)
  mixed-image v = cong read (sym (Reading.vertex v)) ∙ mixed-inverse (G.vertex v)

  abstract
    raw-route-reading : (v : Raw.Node)
      → raw-vertex-route v ≡ ET.diagonal-subdivision-readback U d (G.vertex v) ∙ Equator.subdivision-vertex v
    raw-route-reading v = Paths.prefix-reading (ET.diagonal-subdivision-readback U d (G.vertex v))
        (Equator.subdivision-readback (G.vertex v))
        (cong (Rest.equivalence .fst) (Equator.Relabel.vertex-beta v) ∙ Rest.vertex-beta (Raw.node v))
        (Equator.subdivision-vertex v) (Equator.subdivision-vertex-readback v)
  abstract
    route-factor : (v : Mixed.Node) → route (G.vertex v) ∙ raw-vertex-route (node-from v) ≡ Reading.vertex v
    route-factor v = Paths.route-reading
        (Sub.subdivision-readback (Axes U) Pole (Signs U) (orientation-at-vertex U d)
          (torsor-shape U) (poles-locally U d) (G.vertex v))
        (cong (Equator.subdivision .fst) (Coordinates.inverse-reading (G.vertex v)))
        (ET.diagonal-subdivision-readback U d (G.vertex (node-from v)))
        (Equator.subdivision-vertex (node-from v))
        (raw-vertex-route (node-from v)) (Reading.vertex v)
        (raw-route-reading (node-from v)) (Reading.vertex-computes v)
  abstract
    mixed-to-raw : (v : Mixed.Node)
      → mixed-image v ≡ raw-image (node-from v) ∙ sym (Coloring.compression-reading (G.vertex v))
    mixed-to-raw v = Paths.cancel read (route (G.vertex v)) (raw-vertex-route (node-from v))
      (Reading.vertex v) (Chart.inverse-subdivision (G.vertex (node-from v)))
      (Coloring.compression-reading (G.vertex v)) (route-factor v)

  corner-to : Mixed.Corner → Raw.Corner
  corner-to = C.Coordinates.R.corner-to (Axes U) Pole (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)
  raw-normal-color : (c : Mixed.Corner) (b : Bool)
    → Coloring.Compression.corner-color c ≡ inl b
    → Chart.corner-color (corner-to c) ≡ inl b
  raw-normal-color c b n = sym (Coloring.colors c) ∙ n
  abstract
    normal-reading : (c : Mixed.Corner) (b : Bool) (n : Coloring.Compression.corner-color c ≡ inl b)
      → mixed-image (inl c) ∙ cong Fan.Coordinates.ray n
        ≡ raw-image (node-from (inl c)) ∙ cong Fan.Coordinates.ray (raw-normal-color c b n)
    normal-reading c b n = Paths.ray-reading Fan.Coordinates.ray
      (mixed-image (inl c)) (raw-image (node-from (inl c))) (Coloring.colors c) n (mixed-to-raw (inl c))
