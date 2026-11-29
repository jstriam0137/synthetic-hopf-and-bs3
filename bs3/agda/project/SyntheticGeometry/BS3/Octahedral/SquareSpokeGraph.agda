{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareSpokeGraph where

-- The literal inverse normal-circle chart is the spoke drawing selected
-- by the actual chamber colors, on the whole retained axial equator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as Susp
import Cubical.HITs.S1 as Circle
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.CapLabels as Cap
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
import SyntheticGeometry.BS3.Octahedral.AxisColor as Axis
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.FlagSquareColors as Colors
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as NormalCore
import SyntheticGeometry.BS3.Octahedral.SquareCapSectors as Sectors
import SyntheticGeometry.BS3.Octahedral.SquareSharedCode as SharedCore
import SyntheticGeometry.BS3.Octahedral.PhysicalFlagDrawing as PhysicalCore
import SyntheticGeometry.BS3.Physical.FlagSpokeGraph as Spoke
import SyntheticGeometry.BS3.Physical.SharedAngularCode as Code
import SyntheticGeometry.BS3.Physical.AngularSector as A
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; Bound)
open import SyntheticGeometry.BS3.Physical.FlagRanks

private
  priority : {N A D : Type} → Cap.cap_label A → Cap.cap_label D → N → Labels N A D
  priority (inl a) dg n = inr (inl a)
  priority (inr _) (inl d) n = inr (inr d)
  priority (inr _) (inr _) n = inl n

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)
  module Diagram = E.Coordinates.Restriction U i using (colored-diagram)
  module Raw = E.Coordinates.Raw U i using (ZeroNodes)
  module Color = Colors.Marked U i d using (corner-color; constant-side; mixed-side; module Color)
  module Normal = NormalCore.Marked U i d using (normal-bit; face-bit; normal-vertex; read-normal; avoids-opposite)
  module Physical = PhysicalCore.Marked U i d using (normal-color; module Carrier)
  module Carrier = Physical.Carrier using (axial-first; priority; axial-zero; which-normal; which-axis; which-diagonal; triangle-labels)
  module Shared = SharedCore.Marked U i d using (read; code; valid; initial; on-labels; module Square; module Sectors)
  module Sector (b : Bool) = Sectors.Marked U i d b using (sector; nodes; normal-by-geometry)
  poles = orientation-at-vertex U d i
  angular : Bool ⊎ Signs U i → Labels Bool (Signs U i) (Poles U d)
  angular (inl b) = inl b
  angular (inr s) = inr (inr (poles .fst s))
  nodes = Sector.nodes true
  private
    outer-color : (v : Raw.ZeroNodes) (s : Signs U i)
      → Color.Color.color (v .fst) ≡ inl (poles .fst s)
      → Carrier.axial-first (v .fst) ≡ inr (inr (poles .fst s))
    outer-color v s q = cong₂ (λ a d → Carrier.priority a d (Normal.normal-bit (v .fst))) (v .snd) q
    on-model : (v : Shared.Square.Node) → angular (Shared.initial v .fst) ≡ Carrier.axial-first (nodes .fst v .fst)
    on-model (inl (b , s)) = sym (outer-color (nodes .fst (inl (b , s))) s (cong inl (Color.corner-color b s)))
    on-model (inr (inl b)) = sym (Physical.normal-color b)
    on-model (inr (inr s)) = sym (outer-color (nodes .fst (inr (inr s))) s (Color.constant-side s))
  actual : (v : Raw.ZeroNodes) → angular (Shared.code v .fst) ≡ Carrier.axial-first (v .fst)
  actual v = subst (λ v → angular (Shared.code v .fst) ≡ Carrier.axial-first (v .fst)) (secEq nodes v)
    (cong angular (Shared.on-labels (invEq nodes v)) ∙ on-model (invEq nodes v))
  limit : Flag.Triangles → Signs U i
  limit t = invEq poles (Carrier.which-diagonal t)
  private
    change : (t : Flag.Triangles) (v : Bool ⊎ Signs U i)
      → Bound (Normal.face-bit t) (Carrier.which-axis t) (Carrier.which-diagonal t) (angular v)
      → Spoke.Bounded (Normal.face-bit t) (limit t) v
    change t (inl b) p = p
    change t (inr s) p = sym (retEq poles s) ∙ cong (invEq poles) p
  bounded : (t : Flag.Triangles) (k : Rank) (v : Raw.ZeroNodes)
    → v .fst ≡ rank-vertex Flag.presentation t k → Spoke.Bounded (Normal.face-bit t) (limit t) (Shared.code v .fst)
  bounded t k v p = change t (Shared.code v .fst)
    (subst (Bound (Normal.face-bit t) (Carrier.which-axis t) (Carrier.which-diagonal t))
      (sym (cong Carrier.axial-first p) ∙ sym (actual v)) (Carrier.triangle-labels t k .fst))
  member : (t : Flag.Triangles) (k : Rank) (v : Raw.ZeroNodes)
    → v .fst ≡ rank-vertex Flag.presentation t k → A.member (Sector.sector (Normal.face-bit t)) v
  member t k v p = Sector.normal-by-geometry (Normal.face-bit t) v
    (λ q → Normal.avoids-opposite t k (sym p ∙ q))
  signs : (j : Axes U) → PT.∥ Signs U j ∥₁
  signs j = PT.map (λ e → invEq e true) (signs-locally U j)
  module Certificates = Spoke.SignedCertificates (Axes U) (Signs U) (shape-discrete (torsor-shape U))
    signs (others-inhabited (torsor-shape U)) Diagram.colored-diagram fst fst (λ e → refl) (λ e → refl)
    using (cover)
  circle-is-groupoid : isGroupoid (Jn.join Bool (Signs U i))
  circle-is-groupoid = PT.rec isPropIsGroupoid (λ e → isOfHLevelRespectEquiv 3
    (invEquiv (compEquiv (isoToEquiv (Jn.Iso→joinIso (equivToIso (idEquiv Bool)) (equivToIso e)))
      (compEquiv (invEquiv Susp.Susp≃joinBool) (invEquiv Susp.S¹≃SuspBool)))) Circle.isGroupoidS¹) (signs-locally U i)
  module Graph = Spoke.Graph Flag.presentation Diagram.colored-diagram (two-set (signs-locally U i)) fst Certificates.cover
    Shared.read Shared.code Normal.face-bit limit (λ t → Sector.sector (Normal.face-bit t))
    (λ t → Shared.valid (Normal.face-bit t)) bounded member using (adjacency; module Drawing; module Normalize)
  open Graph public using (adjacency)
  open Graph.Drawing public using (drawing)
  open Graph.Normalize circle-is-groupoid public using (normalizes; at-node; on-edge)
