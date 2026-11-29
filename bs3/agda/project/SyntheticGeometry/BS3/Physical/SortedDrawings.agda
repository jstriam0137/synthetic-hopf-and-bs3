{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SortedDrawings where

-- Sort the complete observed drawing through the original cap-label
-- presentation, retaining its cap radii and the common equatorial table.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel as D
import SyntheticGeometry.BS3.Physical.ObservedDrawingPullback as Pullback
import SyntheticGeometry.BS3.Physical.ObservedMarkedRelabel as Marked
import SyntheticGeometry.BS3.Physical.SplitDrawings as Fill
import SyntheticGeometry.BS3.Physical.SplitCapRadii as R
import SyntheticGeometry.BS3.Physical.SortedTableRim as RimCore
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cone
import SyntheticGeometry.BS3.Physical.ConeObservers as Obs
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Sorted {S : Type} (setS : isSet S)
  (original : P.Presentation ℓ-zero) (setV : isSet (P.Presentation.Vertex original))
  (label : P.Presentation.Vertex original → C.cap_label S)
  (edge-ok : (e : P.Presentation.Edge original)
    → C.compatible (label (P.Presentation.source original e)) (label (P.Presentation.target original e)))
  (face-ok : (t : P.Presentation.Triangle original)
    → C.meets_cap (label (P.Presentation.source original (P.Presentation.first original t)))
      (label (P.Presentation.target original (P.Presentation.first original t)))
      (label (P.Presentation.target original (P.Presentation.last original t)))) where
  module Order = C.Sorted setS original setV label edge-ok face-ok
    using (left; right; cap-left; cap-right; pole-faces; first-edge; last-edge; long-edge;
      p₀₁; p₁₂; p₂₃; total-presentation; total-vertices-set; sorted-relabelling;
      sorted-presentation-path; sorted-realization; vertex-number-readback; face-label;
      module Vertices; module Edges)
  module Boundary = RimCore.Flags Order.left Order.right Order.Vertices.disk Order.Edges.disk
    Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
    Order.p₀₁ Order.p₁₂ Order.p₂₃ using (equator; table; observation; full)

  module Colored {N A Z : Type} (setN : isSet N) (setA : isSet A) (setZ : isSet Z)
    (one : isGroupoid (G.FlagGraph.Plain original)) where
    module Data = D.Colored N A Z setN setA setZ using (Data; module Data; axial-drawing; diagonal-drawing)
    module Pull = Pullback.Along Order.sorted-relabelling N A Z setN setA setZ using (pull; module Compare)
    module Along (original-data : Data.Data original) where
      pulled : Data.Data Order.total-presentation
      pulled = Pull.pull original-data
      module Fields = Data.Data pulled
      sorted-groupoid : isGroupoid (G.FlagGraph.Plain Order.total-presentation)
      sorted-groupoid = subst (λ p → isGroupoid (G.FlagGraph.Plain p)) (sym Order.sorted-presentation-path) one
      module Natural = Pull.Compare Order.total-vertices-set original-data using (axial; diagonal)
      module EquatorCodes = RimCore.Flags.Colored.EquatorColor.Codes
        Order.left Order.right Order.Vertices.disk Order.Edges.disk
        Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
        Order.p₀₁ Order.p₁₂ Order.p₂₃
        setA setZ Order.total-vertices-set sorted-groupoid Fields.color Fields.adjacent
        Boundary.table using (colors; near)
      module EquatorImage = RimCore.Flags.Colored.EquatorColor.Image
        Order.left Order.right Order.Vertices.disk Order.Edges.disk
        Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
        Order.p₀₁ Order.p₁₂ Order.p₂₃
        setA setZ Order.total-vertices-set sorted-groupoid Fields.color Fields.adjacent
        Boundary.table using (image)
      module Observation = Obs.Graph Order.left Order.right
        (λ v → Cone.Coordinates.tag (EquatorCodes.colors v))
        (λ e → Cone.Coordinates.wire _ _ (EquatorCodes.near e))
        using (Observer; module Observation)
      physical : Observation.Observer
      physical = EquatorImage.image Boundary.observation
      abstract
        physical-point : (v : Order.Vertices.zero)
          → Observation.Observation.map physical (G.vertex v) ≡ ray (EquatorCodes.colors v)
        physical-point v = refl
        physical-point-computes : (v : Order.Vertices.zero) → physical-point v ≡ refl
        physical-point-computes v = refl
        physical-node : (v : Order.Vertices.zero)
          → Observation.Observation.node physical v
            ≡ physical-point v ∙ Cone.Coordinates.node (EquatorCodes.colors v)
        physical-node v = refl
      module AtPoints {I : Type} (points : I → Order.Vertices.zero) (target : I → Labels N A Z)
        (marks : (v : I) → Data.Data.color original-data (fst (points v)) ≡ target v) where
        module Naturality = Marked.Colored.Relabel N A Z setN setA setZ
          Order.sorted-relabelling Order.total-vertices-set pulled original-data
          (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl)
          using (module Marks)
        module Complete = Naturality.Marks I (λ v → inl (points v)) target marks marks
          using (axis; diagonal)
        open Complete public using (axis; diagonal)
      module At (choice : R.Choice) (pole : S → A ⊎ Z)
        (permits : (s : S) (v : P.Presentation.Vertex original)
          → C.fits (inl s) (label v) → Cone.Coordinates.Allowed (pole s) (Data.Data.color original-data v))
        (centers : (t : P.Presentation.Triangle original)
          → R.choose choice (Data.Data.axial original-data t) (Data.Data.diagonal original-data t)
            ≡ pole (Order.face-label t)) where
        allowed : (s : S) (v : Order.Vertices.zero ⊎ Order.Vertices.disk s)
          → Cone.Coordinates.Allowed (pole s)
            (Fields.color (G.Seeds.number-seed Order.Vertices.disk s v))
        allowed s v = subst (λ w → Cone.Coordinates.Allowed (pole s) (Data.Data.color original-data w))
          (sym (Order.vertex-number-readback s v))
          (permits s (Order.Vertices.erase s v) (Order.Vertices.fit-erase s v))
        center-path : (s : S) (t : Order.pole-faces s)
          → R.choose choice (Fields.axial (s , t)) (Fields.diagonal (s , t)) ≡ pole s
        center-path s (t , p) = centers t ∙ cong pole p
        module Full = Fill.Flags.Colored.At Order.left Order.right Order.Vertices.disk Order.Edges.disk
          Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
          Order.p₀₁ Order.p₁₂ Order.p₂₃
          setA setZ Order.total-vertices-set sorted-groupoid
          Fields.color Fields.adjacent Fields.normal Fields.axial Fields.diagonal Fields.bounded
          choice pole allowed center-path
          using (observed; comparison; at-vertex; marked; module Native)
        module Rim = RimCore.Flags.Colored.At Order.left Order.right Order.Vertices.disk Order.Edges.disk
          Order.cap-left Order.cap-right Order.pole-faces Order.first-edge Order.last-edge Order.long-edge
          Order.p₀₁ Order.p₁₂ Order.p₂₃
          setA setZ Order.total-vertices-set sorted-groupoid Fields.color Fields.adjacent
          pole allowed using (radial; equatorial; transfers)
        open Full public using (observed; comparison; at-vertex; marked; module Native)
        open Rim public using (radial; equatorial; transfers)
        module EquatorialCone = Cone.Graph setA setZ Order.left Order.right
          EquatorCodes.colors EquatorCodes.near
          (Observation.Observation.map physical) (Observation.Observation.node physical)
          (Observation.Observation.edge physical) using (radial)
        abstract
          equatorial-readback : (s : S) (x : G.Graph _ _ Order.left Order.right)
            → equatorial s x ≡ EquatorialCone.radial (pole s) (λ v → allowed s (inl v)) x
          equatorial-readback s x = refl
