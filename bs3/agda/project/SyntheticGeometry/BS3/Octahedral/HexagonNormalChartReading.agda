{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonNormalChartReading where

-- The inverse normal-chart mark is exactly the physical code reading,
-- including the mixed/consensus route and both actual normal endpoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; isSet⊎)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.InverseReadings as Paths
import SyntheticGeometry.BS3.Physical.InversePointReading as Point
import SyntheticGeometry.BS3.Physical.InverseVertexReading as Vertex
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Half
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as Chart
import SyntheticGeometry.BS3.Octahedral.HexagonFlagNormalization as Normalization
import SyntheticGeometry.BS3.Octahedral.FlagHexagonArc as Arc
import SyntheticGeometry.BS3.Octahedral.HexagonNormalCoordinates as Coordinates
import SyntheticGeometry.BS3.Octahedral.HexagonInverseReadback as Inverse
import SyntheticGeometry.BS3.Octahedral.HexagonNormalReading as CodeSource
import SyntheticGeometry.BS3.Octahedral.DiagonalCanonicalMarks as Marks
import SyntheticGeometry.BS3.Octahedral.DiagonalFlagNormalCocycle as Law
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as Cap
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module H = Chart.Marked U i d using (flagged-equator; module Compression)
  module N = Normalization.Marked U i d
    using (inverse-subdivision; inverse-subdivision-computes; node; negative-node;
      north-reading; south-reading; north-from; south-from)
  module A = Arc.Marked U i d using (positive-color; negative-color; positive-end; negative-end)
  module C = Coordinates.Marked U i d
    using (mixed-normal; mixed-negative; raw-node; raw-flipped; raw-start; raw-end; zero-start; zero-end; canonical-raw)
  module Raw = E.Coordinates.Model U d using (Node; node)
  module Read = Inverse.Marked U i d
    using (read; raw-image; mixed-image; mixed-inverse; normal-reading; raw-normal-color; node-from;
      module Reading; module Mixed; module Coloring)
  module M = Marks.Marked U i d using (zero; at-normal; normal-image)
  module L = Law.Marked U i d using (sigma-positive; sigma-negative; tail)
  module Code = CodeSource.Marked U i d using (color-reading; normal-image; code-normal; tag; module Shared)
  open M public using (zero; at-normal)
  open Code public using (tag)

  mixed-corner : Bool → Read.Mixed.Corner
  mixed-corner true = C.mixed-normal
  mixed-corner false = C.mixed-negative
  initial-node : Bool → Raw.Node
  initial-node b = Read.node-from (inl (mixed-corner b))
  endpoint : (b : Bool) → initial-node b ≡ C.canonical-raw b
  endpoint true = C.raw-start
  endpoint false = C.raw-end
  sigma : (b : Bool)
    → Inverse.Marked.Reading.subdivision U i d .fst (G.vertex (inl (mixed-corner b)))
      ≡ G.vertex (Read.Reading.zero (inl (mixed-corner b)))
  sigma b = Read.Reading.vertex (inl (mixed-corner b))
  terminal : (b : Bool) → Path (Cap.diagonal-equator U d)
    (G.vertex (Raw.node (initial-node b))) (G.vertex (zero b))
  terminal b = cong (G.vertex ∘ Raw.node) (endpoint b)
  mixed-color : (b : Bool) → Read.Coloring.Compression.corner-color (mixed-corner b) ≡ inl b
  mixed-color true = A.positive-color
  mixed-color false = A.negative-color
  initial-color : (b : Bool) → H.Compression.Graph.color (initial-node b) ≡ inl b
  initial-color b = Read.raw-normal-color (mixed-corner b) b (mixed-color b)
  initial-reading : (b : Bool)
    → Read.read (Inverse.Marked.Reading.subdivision U i d .fst (G.vertex (inl (mixed-corner b)))) ≡ J.inl b
  initial-reading b = N.inverse-subdivision (G.vertex (inl (mixed-corner b)))
    ∙ cong Fan.Coordinates.ray (mixed-color b)
  point : (b : Bool)
    → Inverse.Marked.Reading.subdivision U i d .fst (G.vertex (inl (mixed-corner b)))
      ≡ H.flagged-equator .fst (J.inl b)
  point b = Half.Inverse.point (invEquiv H.flagged-equator) (initial-reading b)

  abstract
    inverse-vertex : (v : Read.Mixed.Node)
      → cong Read.read (sym (Read.Reading.vertex v)) ∙ N.inverse-subdivision (G.vertex v)
        ≡ Read.mixed-image v
    inverse-vertex v t = cong Read.read (sym (Read.Reading.vertex v))
      ∙ N.inverse-subdivision-computes (G.vertex v) t
  abstract
    initial-normal : (b : Bool)
      → cong Read.read (sym (sigma b)) ∙ initial-reading b
        ≡ Read.raw-image (initial-node b) ∙ cong Fan.Coordinates.ray (initial-color b)
    initial-normal b = assoc (cong Read.read (sym (sigma b)))
        (N.inverse-subdivision (G.vertex (inl (mixed-corner b)))) (cong Fan.Coordinates.ray (mixed-color b))
      ∙ (λ t → inverse-vertex (inl (mixed-corner b)) t ∙ cong Fan.Coordinates.ray (mixed-color b))
      ∙ Read.normal-reading (mixed-corner b) b (mixed-color b)
  abstract
    moved-normal : (b : Bool)
      → cong Read.read (sym (terminal b))
          ∙ (Read.raw-image (initial-node b) ∙ cong Fan.Coordinates.ray (initial-color b))
        ≡ Code.normal-image b
    moved-normal b = Vertex.natural-normal (G.vertex ∘ Raw.node) H.Compression.Graph.color Read.read
      Fan.Coordinates.ray Read.raw-image (isSet⊎ isSetBool (two-set (signs-locally U i)))
      (endpoint b) (initial-color b) (Code.color-reading b)
  abstract
    endpoint-shape : (b : Bool) → M.at-normal b ≡ sym (point b) ∙ (sigma b ∙ terminal b)
    endpoint-shape true = sym (assoc (sym N.north-from) L.sigma-positive (terminal true))
    endpoint-shape false = refl
  abstract
    normal-image : (b : Bool) → M.normal-image b ≡ Code.normal-image b
    normal-image b = (λ t → cong Read.read (sym (endpoint-shape b t)) ∙ retEq H.flagged-equator (J.inl b))
      ∙ Point.Reading.through-endpoint (invEquiv H.flagged-equator) (initial-reading b) (sigma b ∙ terminal b)
      ∙ sym (Paths.prepend Read.read (sigma b) (terminal b) (initial-reading b))
      ∙ (λ t → cong Read.read (sym (terminal b)) ∙ initial-normal b t)
      ∙ moved-normal b
  abstract
    code-normal : (b : Bool)
      → Code.Shared.code (zero b) .snd ∙ cong Fan.Coordinates.ray (tag b) ≡ M.normal-image b
    code-normal b = Code.code-normal b ∙ sym (normal-image b)
