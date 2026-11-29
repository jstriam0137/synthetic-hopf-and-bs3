{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonSharedCode where

-- Vertex readings and both coherent angular sectors for the exact
-- inverse of the retained flagged hexagon compression.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as ET
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Octahedral.HexagonCapSectors as Sector

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Raw = ET.Coordinates.Model U d using (Node; diagram)
  module Equator = E.Chart.Comparison (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (node-equivalence; dart-equivalence; subdivision-readback)
  module Rest = E.Chart.Comparison.Restriction (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (raw-diagram; colored-diagram; color-set; edge-equivalence; equivalence; relabel-beta)
  module Chart = H.Marked U i d using (flagged-equator; inverse-subdivision; on-graph)
  module FanChart = H.Marked.Compression.Graph U i d using (sector; color)
  read = invEq Chart.flagged-equator
  initial : C.Code Raw.diagram Chart.on-graph
  initial v = FanChart.color v , refl
  initial-valid : (b : Bool) → C.Valid Raw.diagram Chart.on-graph initial b (FanChart.sector b)
  initial-valid b v m = m , sym (rUnit (Fan.Coordinates.spoke b (FanChart.color v) m))
  module FirstStep = C.Push Raw.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
    (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })
    Chart.on-graph (read ∘ Rest.equivalence .fst) initial using (module Given)
  module First = FirstStep.Given
    (λ x → sym (cong read (ET.diagonal-subdivision-readback U d x ∙ Equator.subdivision-readback x))
      ∙ Chart.inverse-subdivision x) using (code; labels; module Sector)
  module SecondStep = C.Push Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (read ∘ Rest.equivalence .fst) read First.code using (module Given)
  module Second = SecondStep.Given (λ x → cong read (Rest.relabel-beta x)) using (code; labels; module Sector)
  code : C.Code Rest.colored-diagram read
  code = Second.code
  module Calibrated (b : Bool) where
    module FirstSector = Sector.Marked.At.First U i d b using (sector)
    first-valid = First.Sector.valid b (FanChart.sector b) (initial-valid b)
    valid : C.Valid Rest.colored-diagram read code b (Sector.Marked.At.sector U i d b)
    valid = Second.Sector.valid b FirstSector.sector first-valid
  valid : (b : Bool) → C.Valid Rest.colored-diagram read code b (Sector.Marked.At.sector U i d b)
  valid = Calibrated.valid
  on-labels : (v : Raw.Node) → code (Equator.node-equivalence .fst v) .fst ≡ FanChart.color v
  on-labels v = Second.labels (Equator.node-equivalence .fst v) ∙ First.labels v
