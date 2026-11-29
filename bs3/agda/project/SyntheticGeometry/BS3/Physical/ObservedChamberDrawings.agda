{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObservedChamberDrawings where

-- Both drawings use the same literal graph.  Their face radii differ
-- by the actual inner-join meridian, with full attaching-circle coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ThreeRayGraph as Draw
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cones
import SyntheticGeometry.BS3.Physical.ObservedCommonFaceRadii as Common
import SyntheticGeometry.BS3.Physical.GluedDrawings as Glued
import SyntheticGeometry.BS3.Physical.MarkedMaps as Maps
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Flag {ℓ : Level} (P : F.Presentation ℓ) {N A D : Type ℓ} (sa : isSet A) (sd : isSet D)
  (color : F.Presentation.Vertex P → Labels N A D)
  (adj : (e : F.Presentation.Edge P) → Adjacent (color (F.Presentation.source P e)) (color (F.Presentation.target P e)))
  (n : F.Presentation.Triangle P → N) (a : F.Presentation.Triangle P → A) (d : F.Presentation.Triangle P → D)
  (bounds : (t : F.Presentation.Triangle P) (k : Rank) → Bound (n t) (a t) (d t) (color (rank-vertex P t k))) where
  open F.Presentation P
  module Plain = G.FlagGraph P using (forget; forget-boundary)
  module Drawing = Draw.Draw source target color adj using (graph)
  graph : F.Graph P → Space N A D
  graph = Drawing.graph ∘ Plain.forget
  module FaceGraph (t : Triangle) = Common.Graph sa sd source target color adj (a t) (d t)
    using (module Face)
  witness = Cones.Coordinates.in-chamber
  module Radii (t : Triangle) = FaceGraph.Face t (first t) (last t) (long t)
    (endpoint₀₁ t) (endpoint₁₂ t) (endpoint₂₃ t)
    (witness (n t) (a t) (d t) (color (rank-vertex P t corner)) (bounds t corner))
    (witness (n t) (a t) (d t) (color (rank-vertex P t middle)) (bounds t middle))
    (witness (n t) (a t) (d t) (color (rank-vertex P t face)) (bounds t face))
    using (axial-boundary; diagonal-boundary; shared-boundary)

  axial : (t : Triangle) (z : C.S¹) → graph (F.boundary-map P (t , z)) ≡ Jn.inr (Jn.inl (a t))
  axial t z = cong Drawing.graph (Plain.forget-boundary (t , z)) ∙ Radii.axial-boundary t z
  diagonal : (t : Triangle) (z : C.S¹) → graph (F.boundary-map P (t , z)) ≡ Jn.inr (Jn.inr (d t))
  diagonal t z = cong Drawing.graph (Plain.forget-boundary (t , z)) ∙ Radii.diagonal-boundary t z
  shared : isGroupoid (Jn.join A D) → (t : Triangle) (z : C.S¹)
    → axial t z ∙ cong Jn.inr (Jn.push (a t) (d t)) ≡ diagonal t z
  shared one t z = sym (assoc (cong Drawing.graph (Plain.forget-boundary (t , z)))
    (Radii.axial-boundary t z) (cong Jn.inr (Jn.push (a t) (d t))))
    ∙ cong (cong Drawing.graph (Plain.forget-boundary (t , z)) ∙_) (Radii.shared-boundary t one z)

  module Filling = Glued.Faces (F.boundary-map P) graph using (filling; module Comparison)
  axial-drawing diagonal-drawing : F.Realization P → Space N A D
  axial-drawing = Filling.filling (λ t → Jn.inr (Jn.inl (a t))) axial
  diagonal-drawing = Filling.filling (λ t → Jn.inr (Jn.inr (d t))) diagonal
  module Comparison (one : isGroupoid (Jn.join A D)) = Filling.Comparison
    (λ t → Jn.inr (Jn.inl (a t))) (λ t → Jn.inr (Jn.inr (d t))) axial diagonal
    (λ t → cong Jn.inr (Jn.push (a t) (d t))) (shared one)
    using (homotopy; marked)
  same : isGroupoid (Jn.join A D) → (x : F.Realization P) → axial-drawing x ≡ diagonal-drawing x
  same = Comparison.homotopy
  at-vertex : (v : Vertex) → axial-drawing (F.realization-vertex v) ≡ ray (color v)
  at-vertex v = refl

  marked : {ℓI : Level} {I : Type ℓI} → isGroupoid (Jn.join A D)
    → (src : I → Vertex) (dst : I → Space N A D) (mark : (b : I) → ray (color (src b)) ≡ dst b)
    → Maps.Compare {src = F.realization-vertex ∘ src} {dst = dst}
      (axial-drawing , mark) (diagonal-drawing , mark)
  marked one src dst mark = Comparison.marked one (F.point ∘ src) dst mark
