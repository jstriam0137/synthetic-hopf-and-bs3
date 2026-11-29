{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.HexagonSpokeGraph where

-- Whole-graph normalization for the exact inverse flagged diagonal
-- equator, using the same physical priority labels as the common drawing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as Susp
import Cubical.HITs.S1 as Circle
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; side-at; poles-locally)
import SyntheticGeometry.BS3.Octahedral.AxisColor as AX
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DG
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorTorsor as E
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as NormalCore
import SyntheticGeometry.BS3.Octahedral.HexagonCompression as H
import SyntheticGeometry.BS3.Octahedral.HexagonCapSectors as Sectors
import SyntheticGeometry.BS3.Octahedral.HexagonSharedCode as SharedCore
import SyntheticGeometry.BS3.Octahedral.PhysicalFlagDrawing as PhysicalCore
import SyntheticGeometry.BS3.Physical.CapFlagCarriers as C
import SyntheticGeometry.BS3.Physical.FlagSpokeGraph as Spoke
import SyntheticGeometry.BS3.Physical.HexagonPriority as Priority
import SyntheticGeometry.BS3.Physical.AngularSector as A
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Bound)
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)
  module Raw = E.Coordinates.Model U d using (ZeroNodes; Node)
  module Shared = SharedCore.Marked U i d using (read; code; valid; on-labels; module Equator; module Rest; module FanChart)
  module Normal = NormalCore.Marked U i d using (normal-bit; face-bit)
  module Chart = H.Marked U i d using (corner-color-readback)
  module Physical = PhysicalCore.Marked U i d using (module Carrier)
  module Carrier = Physical.Carrier using (axial-first; priority; priority-compare; which-normal; which-axis; which-diagonal; triangle-labels)
  module Axis = AX.Coloring (Axes U) (Signs U) (shape-discrete (torsor-shape U)) i using (color)
  module Diagonal = DG.Coloring (Axes U) (Signs U) (Poles U d)
    (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
    (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
    (two-discrete (poles-locally U d)) (side-at U d) using (color)
  module Read = Priority.Corners (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) Normal.normal-bit (Poles U d)
    using (color-read)
  angular : Bool ⊎ Signs U i → Labels Bool (Signs U i) (Poles U d)
  angular = Priority.angular
  nodes = Shared.Equator.node-equivalence
  private
    zero-priority : (v : Raw.ZeroNodes)
      → Carrier.axial-first (v .fst) ≡ C.Priority (Axis.color (v .fst)) (inr tt) (Normal.normal-bit (v .fst))
    zero-priority v = Carrier.priority-compare (Axis.color (v .fst)) (Diagonal.color (v .fst)) (Normal.normal-bit (v .fst))
      ∙ cong (λ dg → C.Priority (Axis.color (v .fst)) dg (Normal.normal-bit (v .fst))) (v .snd)
    on-model : (v : Raw.Node) → angular (Shared.FanChart.color v) ≡ Carrier.axial-first (nodes .fst v .fst)
    on-model (inl c) = cong angular (Chart.corner-color-readback c) ∙ Read.color-read (c .fst)
      ∙ sym (zero-priority (nodes .fst (inl c)))
    on-model (inr f) = sym (zero-priority (nodes .fst (inr f)))
  actual : (v : Raw.ZeroNodes) → angular (Shared.code v .fst) ≡ Carrier.axial-first (v .fst)
  actual v = subst (λ v → angular (Shared.code v .fst) ≡ Carrier.axial-first (v .fst)) (secEq nodes v)
    (cong angular (Shared.on-labels (invEq nodes v)) ∙ on-model (invEq nodes v))
  private
    change : (t : Flag.Triangles) (v : Bool ⊎ Signs U i)
      → Bound (Normal.face-bit t) (Carrier.which-axis t) (Carrier.which-diagonal t) (angular v)
      → Spoke.Bounded (Normal.face-bit t) (Carrier.which-axis t) v
    change t (inl b) p = p
    change t (inr s) p = p
  bounded : (t : Flag.Triangles) (k : Rank) (v : Raw.ZeroNodes)
    → v .fst ≡ rank-vertex Flag.presentation t k
    → Spoke.Bounded (Normal.face-bit t) (Carrier.which-axis t) (Shared.code v .fst)
  bounded t k v p = change t (Shared.code v .fst)
    (subst (Bound (Normal.face-bit t) (Carrier.which-axis t) (Carrier.which-diagonal t))
      (sym (cong Carrier.axial-first p) ∙ sym (actual v)) (Carrier.triangle-labels t k .fst))
  member : (t : Flag.Triangles) (k : Rank) (v : Raw.ZeroNodes)
    → v .fst ≡ rank-vertex Flag.presentation t k
    → A.member (Sectors.Marked.At.sector U i d (Normal.face-bit t)) v
  member = Sectors.Marked.normal-by-geometry U i d
  signs : (j : Axes U) → PT.∥ Signs U j ∥₁
  signs j = PT.map (λ e → invEq e true) (signs-locally U j)
  module Certificates = Spoke.SignedCertificates (Axes U) (Signs U) (shape-discrete (torsor-shape U))
    signs (others-inhabited (torsor-shape U)) Shared.Rest.colored-diagram fst fst (λ e → refl) (λ e → refl)
    using (cover)
  circle-is-groupoid : isGroupoid (Jn.join Bool (Signs U i))
  circle-is-groupoid = PT.rec isPropIsGroupoid (λ e → isOfHLevelRespectEquiv 3
    (invEquiv (compEquiv (isoToEquiv (Jn.Iso→joinIso (equivToIso (idEquiv Bool)) (equivToIso e)))
      (compEquiv (invEquiv Susp.Susp≃joinBool) (invEquiv Susp.S¹≃SuspBool)))) Circle.isGroupoidS¹) (signs-locally U i)
  module Graph = Spoke.Graph Flag.presentation Shared.Rest.colored-diagram (two-set (signs-locally U i)) fst Certificates.cover
    Shared.read Shared.code Normal.face-bit Carrier.which-axis (λ t → Sectors.Marked.At.sector U i d (Normal.face-bit t))
    (λ t → Shared.valid (Normal.face-bit t)) bounded member using (adjacency; module Drawing; module Normalize)
  open Graph public using (adjacency)
  open Graph.Drawing public using (drawing)
  open Graph.Normalize circle-is-groupoid public using (normalizes; at-node; on-edge)
