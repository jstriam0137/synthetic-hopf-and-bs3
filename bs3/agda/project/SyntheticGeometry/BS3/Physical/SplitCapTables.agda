{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SplitCapTables where

-- The actual sorted cap and the common marked triangle have the same
-- complete three-edge table.  The resulting circle trace is calibrated
-- to the retained SplitFlags boundary image, using the produced graph
-- groupoid bound only for equality between the two circle homotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt*)
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.CompositeTableEdges as Composite
import SyntheticGeometry.BS3.Physical.TrianglePerimeter as Perimeter
import SyntheticGeometry.BS3.Physical.TableCircleComparison as Comparison
import SyntheticGeometry.BS3.Physical.CirclePasting as Pasting
import SyntheticGeometry.BS3.Physical.ObservedCommonFaceRadii as CommonRadii
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Cones
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

diagram : {ℓ : Level} → P.Presentation ℓ → R.Diagram ℓ
R.Vertices (diagram p) = P.Presentation.Vertex p
R.Edges (diagram p) = P.Presentation.Edge p
R.source (diagram p) = P.Presentation.source p
R.target (diagram p) = P.Presentation.target p

module Flags {ℓ : Level} {S V E : Type ℓ}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ)
  (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Caps = G.FilteredCaps l r X D a b
    using (subedge; include-cap-graph; module VertexSeeds; module Cap; module Whole)
  module Split = G.FilteredCaps.SplitFlags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (cap-presentation; total-presentation; boundary-image; circle-image;
      source-path; target-source-path; target-path; module CapFlag; module WholeFlag)
  whole = diagram Split.total-presentation
  module Whole = P.Presentation Split.total-presentation
    using (Vertex; Edge; Triangle; source; target; first; last; long; endpoint₀₁; endpoint₁₂; endpoint₂₃)
  module PerimeterTable = B.Tables (Perimeter.diagram {ℓ}) whole
    using (Full; observer; route; module View; module Colored)
  module CircleComparison = Comparison.Tables whole using (at-start; module Colored)

  module Cap (s : S) where
    cap = diagram (Split.cap-presentation s)
    module Table = B.Tables cap whole using (View; Full; observer; module Colored)
    module Chain = Composite.Chain Perimeter.diagram cap whole using (full)
    table : F.Morphism cap whole
    F.vertices table = Caps.VertexSeeds.number-seed s
    F.edges table = Caps.subedge s
    F.left table (inl e) = refl
    F.left table (inr e) = refl
    F.right table (inl e) = refl
    F.right table (inr e) = refl
    observation : Table.View table
    observation = record { map = Caps.include-cap-graph s ; node = λ v → refl ; edge = edge-read }
      where
      edge-read : (e : R.Edges cap)
        → cong (Caps.include-cap-graph s) (G.edge e) ∙ refl
          ≡ refl ∙ cong (F.realize table) (G.edge e)
      edge-read (inl e) = Square→compPath
        (λ i j → doubleCompPath-filler refl (G.edge (inl e)) refl j i)
      edge-read (inr e) = Square→compPath
        (λ i j → doubleCompPath-filler refl (G.edge (inr (s , e))) refl j i)
    cap-full : Table.Full
    cap-full = table , observation
    boundary-base : (e f g : R.Edges cap)
      (q₀₁ : R.source cap e ≡ R.source cap g)
      (q₁₂ : R.target cap e ≡ R.source cap f)
      (q₂₃ : R.target cap f ≡ R.target cap g)
      → cong (G.vertex {l = R.source whole} {r = R.target whole}) (F.left table e)
        ≡ sym (Split.circle-image s e f g q₀₁ q₁₂ q₂₃ Circle.base)
    boundary-base (inl e) f g q₀₁ q₁₂ q₂₃ = refl
    boundary-base (inr e) f g q₀₁ q₁₂ q₂₃ = refl
    module Face (t : T s) where
      module Triangle = Perimeter.Triangle cap (e₀ s t) (e₁ s t) (e₂ s t)
        (p₀₁ s t) (p₁₂ s t) (p₂₃ s t) using (table; on-circle)
      full : PerimeterTable.Full
      full = Chain.full (table , observation) Triangle.table
      circle : Circle.S¹ → R.Realization whole
      circle z = Caps.include-cap-graph s (Split.CapFlag.boundary s (t , z))
      on-circle : (z : Circle.S¹) → PerimeterTable.observer full (Perimeter.tour z) ≡ circle z
      on-circle z = cong (Caps.include-cap-graph s) (Triangle.on-circle z)

  module Colored {N A Z : Type ℓ} (setA : isSet A) (setZ : isSet Z)
    (color : Whole.Vertex → Labels N A Z)
    (adj : (e : Whole.Edge) → Adjacent (color (Whole.source e)) (color (Whole.target e)))
    (normal : Whole.Triangle → N) (axis : Whole.Triangle → A) (diagonal : Whole.Triangle → Z)
    (bounds : (t : Whole.Triangle) (k : Rank)
      → Bound (normal t) (axis t) (diagonal t) (color (rank-vertex Split.total-presentation t k))) where
    module Face (s : S) (t : T s) where
      module Raw = Cap.Face s t using (full; circle; on-circle)
      module Common = CommonRadii.Graph setA setZ Whole.source Whole.target color adj (axis (s , t)) (diagonal (s , t))
        using (Marked; marked; full; module Mark; module Face)
      witness : (k : Rank) → Common.Marked (rank-vertex Split.total-presentation (s , t) k)
      witness k = Cones.Coordinates.in-chamber (normal (s , t)) (axis (s , t)) (diagonal (s , t)) _ (bounds (s , t) k)
      module Boundary = Common.Mark.Face (Whole.first (s , t)) (Whole.last (s , t)) (Whole.long (s , t))
        (Whole.endpoint₀₁ (s , t)) (Whole.endpoint₁₂ (s , t)) (Whole.endpoint₂₃ (s , t))
        (witness corner) (witness middle) (witness face) tt* tt* tt*
        using (left; right; outer; boundary; boundary-agreement)
      module Triangle = Perimeter.Triangle Common.marked Boundary.left Boundary.right Boundary.outer
        (Common.Mark.over (Whole.endpoint₀₁ (s , t)) (witness corner))
        (Common.Mark.over (Whole.endpoint₁₂ (s , t)) (witness middle))
        (Common.Mark.over (Whole.endpoint₂₃ (s , t)) (witness face)) using (table; on-circle)
      module Chain = Composite.Chain Perimeter.diagram Common.marked whole using (full)
      physical : PerimeterTable.Full
      physical = Chain.full Common.full Triangle.table
      circle : Circle.S¹ → R.Realization whole
      circle z = Split.WholeFlag.boundary ((s , t) , z)
      on-circle : (z : Circle.S¹) → PerimeterTable.observer physical (Perimeter.tour z) ≡ circle z
      on-circle z = cong Common.Mark.forget (Triangle.on-circle z) ∙ Boundary.boundary-agreement z
      vertices : (v : Perimeter.Corner {ℓ})
        → F.vertices (Raw.full .fst) v ≡ F.vertices (physical .fst) v
      vertices Perimeter.low = F.left (Cap.table s) (e₀ s t)
      vertices Perimeter.middle = F.right (Cap.table s) (e₀ s t)
      vertices Perimeter.high = F.right (Cap.table s) (e₁ s t)
      edges : (e : Perimeter.Side {ℓ}) → F.edges (Raw.full .fst) e ≡ F.edges (physical .fst) e
      edges Perimeter.short = refl
      edges Perimeter.next = refl
      edges Perimeter.outer = refl
      same-table : isSet Whole.Vertex → Raw.full .fst ≡ physical .fst
      same-table setV = F.morphism-path setV _ _ vertices edges
      same : isSet Whole.Vertex → Raw.full ≡ physical
      same setV = PerimeterTable.route Raw.full physical (same-table setV)
      trace : (setV : isSet Whole.Vertex) (z : Circle.S¹) → Raw.circle z ≡ circle z
      trace setV z = Pasting.route (Raw.on-circle z)
        (cong (λ c → PerimeterTable.observer c (Perimeter.tour z)) (same setV)) (on-circle z)

      trace-at-base : (setV : isSet Whole.Vertex) → trace setV Circle.base ≡ sym (Split.boundary-image s t Circle.base)
      trace-at-base setV = CircleComparison.at-start setV Raw.full physical (same setV)
        refl refl (Raw.on-circle Circle.base) (on-circle Circle.base)
        (rUnit refl) refl (vertices Perimeter.low)
        ∙ Cap.boundary-base s (e₀ s t) (e₁ s t) (e₂ s t) (p₀₁ s t) (p₁₂ s t) (p₂₃ s t)
      trace-calibration : (setV : isSet Whole.Vertex) → isGroupoid (R.Realization whole)
        → (z : Circle.S¹) → trace setV z ≡ sym (Split.boundary-image s t z)
      trace-calibration setV one = Pasting.calibrate one (trace setV)
        (λ z → sym (Split.boundary-image s t z)) (trace-at-base setV)
