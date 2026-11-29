{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonCodeReadings where

-- Complete inverse-chart code readings through both retained hexagon
-- graph changes, with the literal subdivision point route exposed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.CodePushReading as Reading
import SyntheticGeometry.BS3.Physical.CodeReadings as Paths
import SyntheticGeometry.BS3.Physical.InverseReadings as Inverse
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Octahedral.HexagonSharedCode as C
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as ET
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Shared = C.Marked U i d using (read; initial; code; on-labels;
    module Raw; module Chart; module FanChart)
  module Raw = Shared.Raw using (Node; diagram)
  RawPolygon = R.Realization Raw.diagram
  module Chart = Shared.Chart using (inverse-subdivision; on-graph)
  module Equator = E.Chart.Comparison (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (node-equivalence; dart-equivalence; subdivision-readback; module Relabel; module Restriction)
  module Rest = Equator.Restriction using (raw-diagram; colored-diagram; color-set; edge-equivalence;
    equivalence; relabel-beta; vertex-beta; relabel-vertex; module Labels)
  source-path : (x : RawPolygon) → ET.diagonal-subdivision U d .fst x
    ≡ Rest.equivalence .fst (Equator.Relabel.equivalence .fst x)
  source-path = λ x → ET.diagonal-subdivision-readback U d x ∙ Equator.subdivision-readback x
  first-square : (x : RawPolygon)
    → Shared.read (Rest.equivalence .fst (Equator.Relabel.equivalence .fst x)) ≡ Chart.on-graph x
  first-square = λ x → sym (cong Shared.read (source-path x)) ∙ Chart.inverse-subdivision x
  module First = Reading.Push.Given Raw.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
    (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })
    Chart.on-graph (Shared.read ∘ Rest.equivalence .fst) Shared.initial first-square
    using (code; labels; value-change; reading-value)
  module Second = Reading.Push.Given Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (Shared.read ∘ Rest.equivalence .fst) Shared.read First.code
    (λ x → cong Shared.read (Rest.relabel-beta x)) using (code; labels; value-change; reading-value)
  node : Raw.Node → R.Vertices Rest.colored-diagram
  node = Equator.node-equivalence .fst
  value : (v : Raw.Node) → Shared.read (G.vertex (node v)) ≡ Chart.on-graph (G.vertex v)
  value = λ v → Second.value-change (node v) ∙ First.value-change v
  first-path : (v : Raw.Node) → Rest.equivalence .fst (Equator.Relabel.equivalence .fst (G.vertex v))
    ≡ Rest.equivalence .fst (G.vertex (node v))
  first-path = λ v → cong (Rest.equivalence .fst) (Equator.Relabel.vertex-beta v)
  second-path : (v : Raw.Node) → Rest.equivalence .fst (G.vertex (node v)) ≡ G.vertex (node v)
  second-path = λ v → Rest.vertex-beta (node v)
  vertex-route : (v : Raw.Node) → ET.diagonal-subdivision U d .fst (G.vertex v) ≡ G.vertex (node v)
  vertex-route = λ v → source-path (G.vertex v) ∙ first-path v ∙ second-path v
  inverse-image : (v : Raw.Node) → Shared.read (G.vertex (node v)) ≡ Chart.on-graph (G.vertex v)
  inverse-image = λ v → cong Shared.read (sym (vertex-route v)) ∙ Chart.inverse-subdivision (G.vertex v)

  abstract
    reading : (v : Raw.Node) → value v ∙ Shared.initial v .snd
      ≡ Shared.code (node v) .snd ∙ cong Fan.Coordinates.ray (Shared.on-labels v)
    reading v = Paths.compose Fan.Coordinates.ray (Shared.initial v .snd) (First.code (node v) .snd)
      (Second.code (node v) .snd) (First.value-change v) (Second.value-change (node v))
      (First.labels v) (Second.labels (node v)) (First.reading-value v) (Second.reading-value (node v))
    value-reading : (v : Raw.Node) → value v ≡ inverse-image v
    value-reading v = cong (_∙ First.value-change v)
        (Inverse.shift Shared.read (Rest.relabel-beta (G.vertex (node v))) (Rest.vertex-beta (node v))
          (Rest.Labels.vertex-beta (node v)) (Rest.relabel-vertex (node v)))
      ∙ Inverse.three Shared.read (source-path (G.vertex v)) (first-path v) (second-path v)
          (Chart.inverse-subdivision (G.vertex v))
    code-inverse : (v : Raw.Node)
      → Shared.code (node v) .snd ∙ cong Fan.Coordinates.ray (Shared.on-labels v) ≡ inverse-image v
    code-inverse v = sym (reading v) ∙ sym (rUnit (value v)) ∙ value-reading v
