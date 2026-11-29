{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonCapSectors where

-- Coherent angular sectors on the actual diagonal equator, calibrated to
-- the inverse of the literal flagged hexagon compression.  Both graph
-- changes are the existing univalent relabellings, including edge data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as ET
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as C
import SyntheticGeometry.BS3.Physical.AngularSector as A
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Raw = ET.Coordinates.Model U d using (Corner; Node; Polygon; ZeroNodes; diagram)
  module Equator = E.Chart.Comparison (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (node-equivalence; dart-equivalence; subdivision-readback)
  module Rest = E.Chart.Comparison.Restriction (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)
    using (raw-diagram; colored-diagram; color-set; edge-equivalence; equivalence; relabel-beta)
  module Chart = H.Marked U i d using
    (flagged-equator; inverse-subdivision; on-graph; normal-bit-readback; physical-bit; corner-color; corner-color-readback)
  module FanChart = H.Marked.Compression.Graph U i d using (sector; color)
  module Criterion = C.Coordinates (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) Chart.physical-bit
    using (corner-color; face-bit; allows)
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)

  module At (b : Bool) where
    module FirstStep = A.Push Raw.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
      (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })
      Chart.on-graph (invEq Chart.flagged-equator ∘ Rest.equivalence .fst)
      (J.inl b) (FanChart.sector b)
      using (module Given)
    module First = FirstStep.Given
      (λ x → sym (cong (invEq Chart.flagged-equator)
        (ET.diagonal-subdivision-readback U d x ∙ Equator.subdivision-readback x))
        ∙ Chart.inverse-subdivision x)
      using (sector; put)

    module SecondStep = A.Push Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
      (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
      (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
      (invEq Chart.flagged-equator ∘ Rest.equivalence .fst)
      (invEq Chart.flagged-equator) (J.inl b) First.sector
      using (module Given)
    module Second = SecondStep.Given
      (λ x → cong (invEq Chart.flagged-equator) (Rest.relabel-beta x))
      using (sector; put)

    sector = Second.sector
    put : (v : Raw.Node) → A.member (FanChart.sector b) v
      → A.member sector (Equator.node-equivalence .fst v)
    put v h = Second.put (Equator.node-equivalence .fst v) (First.put v h)

  raw-by-geometry : (t : Flag.Triangles) (r : Rank) (v : Raw.Node)
    → (Equator.node-equivalence .fst v) .fst ≡ rank-vertex Flag.presentation t r
    → A.member (FanChart.sector (Criterion.face-bit t)) v
  raw-by-geometry t r (inl c) h = subst (Fan.Coordinates.member (Criterion.face-bit t))
    (sym (Chart.corner-color-readback c)) (Criterion.allows t r (c .fst) h)
  raw-by-geometry t r (inr f) h = tt

  normal-by-geometry : (t : Flag.Triangles) (r : Rank) (v : Raw.ZeroNodes)
    → v .fst ≡ rank-vertex Flag.presentation t r
    → A.member (At.sector (Criterion.face-bit t)) v
  normal-by-geometry t r v h = subst (A.member (At.sector (Criterion.face-bit t)))
    (secEq Equator.node-equivalence v)
    (At.put (Criterion.face-bit t) (invEq Equator.node-equivalence v)
      (raw-by-geometry t r (invEq Equator.node-equivalence v)
        (cong fst (secEq Equator.node-equivalence v) ∙ h)))
