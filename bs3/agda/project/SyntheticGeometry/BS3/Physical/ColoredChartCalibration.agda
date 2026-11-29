{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ColoredChartCalibration where

-- Retain the exact old full-subcomplex cap chart while exposing its raw
-- drawing coordinate and the readback at every equatorial vertex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
import Cubical.HITs.S1 as Circle
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCone as Cone
import SyntheticGeometry.BS3.Physical.CapCells as Cell
import SyntheticGeometry.BS3.Physical.CapChartCalibration as Calibration
import SyntheticGeometry.BS3.Physical.SortedRim as Rim

module Chart {ℓ : Level} {S : Type ℓ} (set-S : isSet S) (decide : Discrete S)
  (original : F.Presentation ℓ) (set-vertices : isSet (F.Presentation.Vertex original))
  (label : F.Presentation.Vertex original → C.cap_label S)
  (edge-ok : (e : F.Presentation.Edge original)
    → C.compatible (label (F.Presentation.source original e)) (label (F.Presentation.target original e)))
  (face-ok : (t : F.Presentation.Triangle original)
    → C.meets_cap (label (F.Presentation.source original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.last original t)))) where
  module Sorted = C.Sorted set-S original set-vertices label edge-ok face-ok
    using (left; right; cap-left; cap-right; pole-faces; sorted-realization; sorted-relabelling;
      total-vertices-set; Equator; module Vertices; module Edges; module Split; module Closed)
  module Closed = Sorted.Closed decide using (full-cap-chart; cap-contractions; module Raw)
  module Split = Sorted.Split using (whole-to-raw; closed-cap-disks; module Raw; module CapFlag)
  module Caps = G.FilteredCaps Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right using (CapGraph; cap-equator)
  module Raw = Split.Raw using (RawTotal; RawCap; raw-polar-chart)
  module Cells = Cell.Chart Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right using (module Faces)
  module Literal = Cells.Faces Sorted.pole-faces Circle.S¹ Split.CapFlag.boundary using (attach-chart)
  module Calibrate = Calibration.Chart Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right Sorted.pole-faces Circle.S¹ Split.CapFlag.boundary using (normalization)
  module Boundary = Rim.Geometry Sorted.left Sorted.right Sorted.Vertices.disk Sorted.Edges.disk
    Sorted.cap-left Sorted.cap-right using (rim; outside)
  module Collapse = Cone.Family Caps.CapGraph Caps.cap-equator using (cone)

  origin : F.Realization original ≃ Raw.RawTotal
  origin = compEquiv (invEquiv Sorted.sorted-realization) Split.whole-to-raw

  origin-zero : (v : Sorted.Vertices.zero)
    → origin .fst (F.realization-vertex (fst v)) ≡ P.inl (Boundary.rim (G.vertex v))
  origin-zero v = cong (Split.whole-to-raw .fst)
    (cong (invEq Sorted.sorted-realization)
      (sym (F.relabel-vertex-beta Sorted.sorted-relabelling Sorted.total-vertices-set (inl v)))
      ∙ retEq Sorted.sorted-realization (F.realization-vertex (inl v)))

  raw-disks : ((s : S) → isContr (Closed.Raw.Realization s)) → (s : S) → isContr (Raw.RawCap s)
  raw-disks disks = Split.closed-cap-disks (Closed.cap-contractions disks)

  abstract
    raw-chart-readback : (disks : (s : S) → isContr (Closed.Raw.Realization s))
      (x : F.Realization original)
      → Closed.full-cap-chart disks .fst x ≡ Raw.raw-polar-chart (raw-disks disks) .fst (origin .fst x)
    raw-chart-readback disks x = refl

  normalization : (disks : (s : S) → isContr (Closed.Raw.Realization s)) (x : F.Realization original)
    → Closed.full-cap-chart disks .fst x ≡ Literal.attach-chart (origin .fst x)
  normalization disks x = Calibrate.normalization (raw-disks disks) (origin .fst x)

  on-equator : (disks : (s : S) → isContr (Closed.Raw.Realization s)) (v : Sorted.Vertices.zero)
    → Closed.full-cap-chart disks .fst (F.realization-vertex (fst v)) ≡ J.inr (G.vertex v)
  on-equator disks v = normalization disks (F.realization-vertex (fst v))
    ∙ cong Literal.attach-chart (origin-zero v)
    ∙ cong Collapse.cone (Boundary.outside (G.vertex v))
