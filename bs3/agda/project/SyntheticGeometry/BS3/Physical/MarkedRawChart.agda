{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MarkedRawChart where

-- Combine the full common filling with the retained raw cap chart.
-- The comparison records its exact equatorial marks, not merely the
-- homotopy class of the resulting map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl)
import Cubical.HITs.Join as Jn
import Cubical.HITs.S1 as Circle
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SplitDrawings as Drawing
import SyntheticGeometry.BS3.Physical.SplitCapRadii as Radii
import SyntheticGeometry.BS3.Physical.ChartFromRim as Chart
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.TrianglePerimeter as Perimeter
import SyntheticGeometry.BS3.Physical.SplitCapTables as TablesCore
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
import SyntheticGeometry.BS3.Physical.SortedRim as Rim
import SyntheticGeometry.BS3.Physical.SortedTableRim as EquatorRim
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Flags {S V E : Type}
  (l r : E → V) (X D : S → Type) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type) (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Tables = TablesCore.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ using (whole; module Whole; module Caps)
  module Split = G.FilteredCaps.SplitFlags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (total-presentation; whole-to-raw; module CapFlag)
  module Raw = G.FilteredCaps.RawFaces l r X D a b T Circle.S¹ Split.CapFlag.boundary
    using (RawCap; RawTotal; raw-polar-chart)
  module Boundary = Rim.Geometry l r X D a b using (rim; part; included)

  module Colored {N A Z : Type} (setA : isSet A) (setZ : isSet Z)
    (setV : isSet Tables.Whole.Vertex) (one : isGroupoid Tables.Caps.Whole.Union)
    (color : Tables.Whole.Vertex → Labels N A Z)
    (adj : (e : Tables.Whole.Edge) → Adjacent (color (Tables.Whole.source e)) (color (Tables.Whole.target e)))
    (normal : Tables.Whole.Triangle → N) (axis : Tables.Whole.Triangle → A) (diag : Tables.Whole.Triangle → Z)
    (bounds : (t : Tables.Whole.Triangle) (k : Rank)
      → Bound (normal t) (axis t) (diag t) (color (rank-vertex Split.total-presentation t k))) where
    module Color = B.Tables.Colored Perimeter.diagram Tables.whole setA setZ color adj using (graph; center; Allowed)
    module At (choice : Radii.Choice) (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s) → Color.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v)))
      (center-path : (s : S) (t : T s) → Radii.choose choice (axis (s , t)) (diag (s , t)) ≡ pole s) where
      module Fill = Drawing.Flags.Colored.At l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
        setA setZ setV one color adj normal axis diag bounds choice pole ok center-path
        using (observed; comparison; at-vertex; module Native)
      module Radial = Radii.Flags.Colored.At l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
        setA setZ setV one color adj normal axis diag bounds choice pole ok center-path using (radial)
      module Equator = EquatorRim.Flags.Colored.At l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
        setA setZ setV one color adj pole ok using (equatorial; transfers)
      module Post (post : Jn.join S (G.Graph V E l r) → Space N A Z)
        (radial : (s : S) (z : Tables.Caps.Cap.Union s)
          → Color.graph (Tables.Caps.include-cap-graph s z) ≡ post (Jn.inl s))
        (h : (q : G.Graph V E l r) → Color.graph (Boundary.rim q) ≡ post (Jn.inr q))
        (m : (s : S) (q : G.Graph V E l r)
          → cong Color.graph (sym (Boundary.included s q)) ∙ radial s (Boundary.part s q)
            ≡ h q ∙ cong post (sym (Jn.push s q)))
        (at-pole : (s : S) → Color.center (pole s) ≡ post (Jn.inl s))
        (joins : (s : S) (z : Tables.Caps.Cap.Union s) → Radial.radial s z ∙ at-pole s ≡ radial s z) where
        module Native = Chart.Chart.Drawing.Faces l r X D a b post Color.graph radial h m
          T Circle.S¹ Split.CapFlag.boundary (Color.center ∘ pole) Radial.radial at-pole joins
          using (compare; on-equator; marked-equator; module Draw)
        raw-same : (x : Raw.RawTotal) → Fill.Native.raw x ≡ Native.Draw.drawing x
        raw-same (P.inl x) = refl
        raw-same (P.inr t) = refl
        raw-same (P.push (s , t , z) i) = refl
        module Disks (disks : (s : S) → isContr (Raw.RawCap s)) where
          chart : F.Realization Split.total-presentation → Jn.join S (G.Graph V E l r)
          chart x = Raw.raw-polar-chart disks .fst (Split.whole-to-raw .fst x)
          comparison : (x : F.Realization Split.total-presentation) → Fill.observed x ≡ post (chart x)
          comparison x = sym (Fill.comparison x) ∙ raw-same (Split.whole-to-raw .fst x)
            ∙ Native.compare disks (Split.whole-to-raw .fst x)
          at-point : (v : V) → comparison (F.realization-vertex (inl v))
            ≡ Native.compare disks (P.inl (Boundary.rim (G.vertex v)))
          at-point v = cong (λ p → sym p ∙ (refl ∙ Native.compare disks (P.inl (Boundary.rim (G.vertex v)))))
              (Fill.at-vertex (inl v))
            ∙ sym (lUnit (refl ∙ Native.compare disks (P.inl (Boundary.rim (G.vertex v)))))
            ∙ sym (lUnit (Native.compare disks (P.inl (Boundary.rim (G.vertex v)))))
          equator-mark : (v : V) → post (chart (F.realization-vertex (inl v))) ≡ post (Jn.inr (G.vertex v))
          equator-mark v = cong post (Native.on-equator disks (G.vertex v))
          marked-equator : (v : V) → comparison (F.realization-vertex (inl v)) ∙ equator-mark v ≡ h (G.vertex v)
          marked-equator v = cong (_∙ equator-mark v) (at-point v) ∙ Native.marked-equator disks (G.vertex v)
          marked : {I : Type} (points : I → V) (dest : I → Space N A Z)
            (physical-mark : (v : I) → ray (color (inl (points v))) ≡ dest v)
            (tail : (v : I) → post (Jn.inr (G.vertex (points v))) ≡ dest v)
            (rim-marks : (v : I) → h (G.vertex (points v)) ∙ tail v ≡ physical-mark v)
            → M.Compare {src = F.realization-vertex ∘ inl ∘ points} {dst = dest}
              (Fill.observed , physical-mark) (post ∘ chart , λ v → equator-mark (points v) ∙ tail v)
          marked points dest physical-mark tail rim-marks = comparison , λ v →
            assoc (comparison (F.realization-vertex (inl (points v)))) (equator-mark (points v)) (tail v)
            ∙ cong (_∙ tail v) (marked-equator (points v)) ∙ rim-marks v

      module FromMeridians (post : Jn.join S (G.Graph V E l r) → Space N A Z)
        (at-pole : (s : S) → Color.center (pole s) ≡ post (Jn.inl s))
        (h : (q : G.Graph V E l r) → Color.graph (Boundary.rim q) ≡ post (Jn.inr q))
        (meridians : (s : S) (q : G.Graph V E l r)
          → Equator.equatorial s q ∙ at-pole s ≡ h q ∙ cong post (sym (Jn.push s q))) where
        radial : (s : S) (z : Tables.Caps.Cap.Union s)
          → Color.graph (Tables.Caps.include-cap-graph s z) ≡ post (Jn.inl s)
        radial s z = Radial.radial s z ∙ at-pole s
        rim-equation : (s : S) (q : G.Graph V E l r)
          → cong Color.graph (sym (Boundary.included s q)) ∙ radial s (Boundary.part s q)
            ≡ h q ∙ cong post (sym (Jn.push s q))
        rim-equation s q = assoc (cong Color.graph (sym (Boundary.included s q)))
            (Radial.radial s (Boundary.part s q)) (at-pole s)
          ∙ cong (_∙ at-pole s) (Equator.transfers s q) ∙ meridians s q
        module Complete = Post post radial h rim-equation at-pole (λ s z → refl) using (module Disks)
        open Complete public using (module Disks)
