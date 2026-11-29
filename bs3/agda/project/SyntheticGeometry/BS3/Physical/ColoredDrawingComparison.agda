{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ColoredDrawingComparison where

-- Assemble the full observed drawing and the retained colored cap chart
-- before specializing the finite geometry.  All normal marks descend
-- through the actual sorted-realization equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagSubcomplex as Sub
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel as DataCore
import SyntheticGeometry.BS3.Physical.SortedDrawings as S
import SyntheticGeometry.BS3.Physical.SplitDrawingReadback as Readback
import SyntheticGeometry.BS3.Physical.SplitDrawings as FillCore
import SyntheticGeometry.BS3.Physical.MarkedRawChart as Raw
import SyntheticGeometry.BS3.Physical.ColoredChartCalibration as Cal
import SyntheticGeometry.BS3.Physical.ColoredMarkedReindex as Reindex
import SyntheticGeometry.BS3.Physical.SplitCapRadii as R
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cone
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
import SyntheticGeometry.BS3.Physical.MarkedCalculation as Result
import SyntheticGeometry.BS3.Physical.MarkedMapReadback as MapReading
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Chart {S : Type} (setS : isSet S) (decide : Discrete S)
  (original : F.Presentation ℓ-zero) (setV : isSet (F.Presentation.Vertex original))
  (label : F.Presentation.Vertex original → C.cap_label S)
  (edge-ok : (e : F.Presentation.Edge original)
    → C.compatible (label (F.Presentation.source original e)) (label (F.Presentation.target original e)))
  (face-ok : (t : F.Presentation.Triangle original)
    → C.meets_cap (label (F.Presentation.source original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.first original t)))
      (label (F.Presentation.target original (F.Presentation.last original t)))) where
  module Order = C.Sorted setS original setV label edge-ok face-ok
    using (left; right; cap-left; cap-right; pole-faces; first-edge; last-edge; long-edge;
      p₀₁; p₁₂; p₂₃; sorted-realization; sorted-relabelling; total-presentation; total-vertices-set; face-label; Equator;
      module Vertices; module Edges)
  module Calibration = Cal.Chart setS decide original setV label edge-ok face-ok using (raw-disks; on-equator)
  module ClosedCap (s : S) = Sub.Subcomplex original (C.keep decide label s) using (Realization)
  module Closed = C.Sorted.Closed setS original setV label edge-ok face-ok decide using (full-cap-chart)

  module Colored {N A Z : Type} (setN : isSet N) (setA : isSet A) (setZ : isSet Z)
    (one : isGroupoid (G.FlagGraph.Plain original)) where
    module Data = DataCore.Colored N A Z setN setA setZ using (Data; module Data; axial-drawing; diagonal-drawing)
    selected : (p : F.Presentation ℓ-zero) → Data.Data p → R.Choice → F.Realization p → Space N A Z
    selected p payload R.axial = Data.axial-drawing p payload
    selected p payload R.diagonal = Data.diagonal-drawing p payload
    selected-marked : (p : F.Presentation ℓ-zero) (payload : Data.Data p) (c : R.Choice)
      {I : Type} (points : I → F.Presentation.Vertex p) (target : I → Labels N A Z)
      (marks : (v : I) → Data.Data.color payload (points v) ≡ target v)
      → M.Maps (F.realization-vertex {P = p} ∘ points) (ray ∘ target)
    selected-marked p payload R.axial points target marks = Data.axial-drawing p payload , λ v → cong ray (marks v)
    selected-marked p payload R.diagonal points target marks = Data.diagonal-drawing p payload , λ v → cong ray (marks v)

    module Along (payload : Data.Data original) where
      module Sorted = S.Sorted.Colored.Along setS original setV label edge-ok face-ok
        setN setA setZ one payload using (pulled; sorted-groupoid; physical; module Observation; module Fields; module AtPoints)
      module Fields = Sorted.Fields
      module Reading = Readback.Flags.Colored Order.left Order.right Order.Vertices.disk Order.Edges.disk
        Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
        Order.p₀₁ Order.p₁₂ Order.p₂₃ setA setZ Order.total-vertices-set Sorted.sorted-groupoid
        Fields.color Fields.adjacent Fields.normal Fields.axial Fields.diagonal Fields.bounded
        using (module Axial; module Diagonal)

      module At (choice : R.Choice) (pole : S → A ⊎ Z)
        (permits : (s : S) (v : F.Presentation.Vertex original)
          → C.fits (inl s) (label v) → Cone.Coordinates.Allowed (pole s) (Data.Data.color payload v))
        (centers : (t : F.Presentation.Triangle original)
          → R.choose choice (Data.Data.axial payload t) (Data.Data.diagonal payload t) ≡ pole (Order.face-label t)) where
        module Fill = S.Sorted.Colored.Along.At setS original setV label edge-ok face-ok
          setN setA setZ one payload choice pole permits centers
          using (allowed; center-path; observed; equatorial)

        module Post (post : Jn.join S Order.Equator → Space N A Z)
          (at-pole : (s : S) → Jn.inr (Cone.Coordinates.angle {N = N} (pole s)) ≡ post (Jn.inl s))
          (h : (q : Order.Equator) → Sorted.Observation.Observation.map Sorted.physical q ≡ post (Jn.inr q))
          (meridians : (s : S) (q : Order.Equator)
            → Fill.equatorial s q ∙ at-pole s ≡ h q ∙ cong post (sym (Jn.push s q))) where
          module Complete = Raw.Flags.Colored.At.FromMeridians
            Order.left Order.right Order.Vertices.disk Order.Edges.disk
            Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
            Order.p₀₁ Order.p₁₂ Order.p₂₃ setA setZ Order.total-vertices-set Sorted.sorted-groupoid
            Fields.color Fields.adjacent Fields.normal Fields.axial Fields.diagonal Fields.bounded
            choice pole Fill.allowed Fill.center-path post at-pole h meridians using (module Disks)
          module Disks (disks : (s : S) → isContr (ClosedCap.Realization s)) where
            module RawComplete = Complete.Disks (Calibration.raw-disks disks) using (marked)
            module Points {I : Type} (points : I → Order.Vertices.zero)
              (target : I → Labels N A Z)
              (marks : (v : I) → Data.Data.color payload (fst (points v)) ≡ target v)
              (tail : (v : I) → post (Jn.inr (G.vertex (points v))) ≡ ray (target v))
              (rim-marks : (v : I) → h (G.vertex (points v)) ∙ tail v ≡ cong ray (marks v)) where
              module Natural = Sorted.AtPoints points target marks using (axis; diagonal)
              module Descend = Reindex.Chart.At.Post setS decide original setV label edge-ok face-ok disks points post (ray ∘ target) tail using (final; descend)
              old = selected-marked original payload choice (fst ∘ points) target marks
              sorted = selected-marked Order.total-presentation Sorted.pulled choice (inl ∘ points) target marks
              natural : M.Compare
                (M.pre (Order.sorted-realization .fst)
                  (λ v → F.relabel-vertex-beta
                    (Order.sorted-relabelling)
                    Order.total-vertices-set (inl (points v))) old) sorted
              natural = choose choice
                where
                choose : (c : R.Choice) → M.Compare
                  (M.pre (Order.sorted-realization .fst)
                    (λ v → F.relabel-vertex-beta
                      (Order.sorted-relabelling)
                      Order.total-vertices-set (inl (points v)))
                    (selected-marked original payload c (fst ∘ points) target marks))
                  (selected-marked Order.total-presentation Sorted.pulled c (inl ∘ points) target marks)
                choose R.axial = Natural.axis
                choose R.diagonal = Natural.diagonal
              readback : M.Compare sorted (Fill.observed , λ v → cong ray (marks v))
              readback = choose choice Fill.center-path
                where
                choose : (c : R.Choice)
                  (p : (s : S) (t : Order.pole-faces s)
                    → R.choose c (Fields.axial (s , t)) (Fields.diagonal (s , t)) ≡ pole s)
                  → M.Compare (selected-marked Order.total-presentation Sorted.pulled c (inl ∘ points) target marks)
                    (FillCore.Flags.Colored.At.observed
                      Order.left Order.right Order.Vertices.disk Order.Edges.disk
                      Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
                      Order.p₀₁ Order.p₁₂ Order.p₂₃ setA setZ Order.total-vertices-set Sorted.sorted-groupoid
                      Fields.color Fields.adjacent Fields.normal Fields.axial Fields.diagonal Fields.bounded
                      c pole Fill.allowed p , λ v → cong ray (marks v))
                choose R.axial p = Reading.Axial.marked pole Fill.allowed p (inl ∘ points) (ray ∘ target) (λ v → cong ray (marks v))
                choose R.diagonal p = Reading.Diagonal.marked pole Fill.allowed p (inl ∘ points) (ray ∘ target) (λ v → cong ray (marks v))
              final : M.Maps (F.realization-vertex {P = original} ∘ fst ∘ points) (ray ∘ target)
              final = post ∘ Closed.full-cap-chart disks .fst ,
                λ v → cong post (Calibration.on-equator disks (points v)) ∙ tail v
              abstract
                final-readback : Descend.final ≡ final
                final-readback = refl
                comparison : M.Compare old final
                comparison = M.compose (Descend.descend old sorted natural
                  (M.compose readback (RawComplete.marked points (ray ∘ target) (λ v → cong ray (marks v)) tail rim-marks)))
                  (M.from-path final-readback)

              calculation : Result.Calculation (F.realization-vertex {P = original} ∘ fst ∘ points) (ray ∘ target)
              calculation = Result.calculate old final comparison

              module Retained (cap : F.Realization original → Jn.join S Order.Equator)
                (cap-readback : (x : F.Realization original) → cap x ≡ Closed.full-cap-chart disks .fst x)
                (equatorial : (v : I) → cap (F.realization-vertex (fst (points v))) ≡ Jn.inr (G.vertex (points v)))
                (equatorial-computes : (v : I) → equatorial v
                  ≡ cap-readback (F.realization-vertex (fst (points v))) ∙ Calibration.on-equator disks (points v)) where
                module Transfer = MapReading.Reading cap (Closed.full-cap-chart disks .fst) cap-readback
                  (F.realization-vertex {P = original} ∘ fst ∘ points) (Jn.inr ∘ G.vertex ∘ points)
                  (λ v → Calibration.on-equator disks (points v)) equatorial equatorial-computes
                  post (ray ∘ target) tail using (retained; comparison)
                exact = Transfer.retained
                abstract
                  retained-comparison : M.Compare old exact
                  retained-comparison = M.compose comparison (M.reverse Transfer.comparison)
                retained-calculation : Result.Calculation (F.realization-vertex {P = original} ∘ fst ∘ points) (ray ∘ target)
                retained-calculation = Result.calculate old exact retained-comparison
