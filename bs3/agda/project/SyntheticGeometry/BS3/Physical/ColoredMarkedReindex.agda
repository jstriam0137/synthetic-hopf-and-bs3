{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ColoredMarkedReindex where

-- The complete marked source transport for the exact retained colored
-- cap chart, with its existing on-equator paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.HITs.Join as Jn
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.FlagSubcomplex as Sub
import SyntheticGeometry.BS3.Physical.CapChartCalibration as RawCalibration
import SyntheticGeometry.BS3.Physical.CapCells as Cells
import SyntheticGeometry.BS3.Physical.CapCone as Cone
import SyntheticGeometry.BS3.Physical.SortedRim as Rim
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ColoredChartCalibration as Cal
import SyntheticGeometry.BS3.Physical.MarkedChartReindex as Reindex
import SyntheticGeometry.BS3.Physical.MarkedTarget as Target
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
import SyntheticGeometry.BS3.Physical.MarkedMapsEquivalence as E

module Chart {S : Type} (setS : isSet S) (decide : Discrete S)
  (original : F.Presentation ℓ-zero) (setV : isSet (F.Presentation.Vertex original))
  (label : F.Presentation.Vertex original → C.cap_label S)
  (edge-ok : (e : F.Presentation.Edge original)
    → C.compatible (label (F.Presentation.source original e)) (label (F.Presentation.target original e)))
  (face-ok : (t : F.Presentation.Triangle original)
    → C.meets_cap (label (F.Presentation.source original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.last original t)))) where
  module Calibrate = Cal.Chart setS decide original setV label edge-ok face-ok
    using (raw-disks; on-equator)
  module Sorted = C.Sorted setS original setV label edge-ok face-ok
    using (sorted-realization; sorted-relabelling; total-vertices-set; total-presentation; Equator;
      left; right; cap-left; cap-right; pole-faces; first-edge; last-edge; long-edge;
      p₀₁; p₁₂; p₂₃; module Vertices; module Edges)
  module Split = G.FilteredCaps.SplitFlags Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right Sorted.pole-faces Sorted.first-edge Sorted.last-edge Sorted.long-edge
    Sorted.p₀₁ Sorted.p₁₂ Sorted.p₂₃ using (whole-to-raw; module CapFlag)
  module Raw = G.FilteredCaps.RawFaces Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right Sorted.pole-faces Circle.S¹ Split.CapFlag.boundary using (raw-polar-chart)
  module Closed = C.Sorted.Closed setS original setV label edge-ok face-ok decide using (full-cap-chart)
  module ClosedCap (s : S) = Sub.Subcomplex original (C.keep decide label s) using (Realization)
  module Literal = Cells.Chart.Faces Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right Sorted.pole-faces Circle.S¹ Split.CapFlag.boundary using (attach-chart)
  module Normal = RawCalibration.Chart Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right Sorted.pole-faces Circle.S¹ Split.CapFlag.boundary using (normalization)
  module Boundary = Rim.Geometry Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right using (outside)
  module Caps = G.FilteredCaps Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right using (CapGraph; cap-equator)
  module Collapse = Cone.Family Caps.CapGraph Caps.cap-equator using (cone)

  module At (disks : (s : S) → isContr (ClosedCap.Realization s))
    {I : Type} (points : I → Sorted.Vertices.zero) where
    start : I → F.Realization Sorted.total-presentation
    start v = F.realization-vertex (inl (points v))
    source : I → F.Realization original
    source v = F.realization-vertex (fst (points v))
    beta : (v : I) → Sorted.sorted-realization .fst (start v) ≡ source v
    beta v = F.relabel-vertex-beta Sorted.sorted-relabelling Sorted.total-vertices-set (inl (points v))
    raw : F.Realization Sorted.total-presentation → Jn.join S Sorted.Equator
    raw = Raw.raw-polar-chart (Calibrate.raw-disks disks) .fst ∘ Split.whole-to-raw .fst
    literal : F.Realization Sorted.total-presentation → Jn.join S Sorted.Equator
    literal = Literal.attach-chart ∘ Split.whole-to-raw .fst
    module Native = Reindex.Reindex Sorted.sorted-realization start source beta raw literal
      (λ x → Normal.normalization (Calibrate.raw-disks disks) (Split.whole-to-raw .fst x))
      (λ v → Jn.inr (G.vertex (points v)))
      (λ v → cong Collapse.cone (Boundary.outside (G.vertex (points v))))
      using (sorted; original; comparison; original-mark; module Post)
    original-readback : Native.original
      ≡ (Closed.full-cap-chart disks .fst , λ v → Calibrate.on-equator disks (points v))
    original-readback = refl
    module Post {Y : Type} (post : Jn.join S Sorted.Equator → Y)
      (target : I → Y) (tail : (v : I) → post (Jn.inr (G.vertex (points v))) ≡ target v)
      = Native.Post post target tail using (final; compare) renaming (moved to sorted; finish to descend)
