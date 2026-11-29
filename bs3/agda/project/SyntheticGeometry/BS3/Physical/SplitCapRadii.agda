{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SplitCapRadii where

-- Full radial comparison on each literal sorted attaching circle.
-- Both inputs use the same retained graph-table interpreter; the whole
-- graph homotopy is calibrated before its image in the outer join.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.SplitCapTables as TableSetup
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.ChamberConeRestriction as Restrict
import SyntheticGeometry.BS3.Physical.TableCircleComparison as Comparison
import SyntheticGeometry.BS3.Physical.TrianglePerimeter as Perimeter
import SyntheticGeometry.BS3.Physical.ThreeRayCones as C
import SyntheticGeometry.BS3.Physical.ObservedCommonFaceRadii as Common
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

data Choice : Type₀ where
  axial diagonal : Choice

choose : {ℓ : Level} {A D : Type ℓ} → Choice → A → D → A ⊎ D
choose axial a d = inl a
choose diagonal a d = inr d

allow-choice : {ℓ : Level} {N A D : Type ℓ} (choice : Choice) (a : A) (d : D) (v : Labels N A D)
  → C.Coordinates.Allowed (inl a) v → C.Coordinates.Allowed (inr d) v
  → C.Coordinates.Allowed (choose choice a d) v
allow-choice axial a d v x y = x
allow-choice diagonal a d v x y = y

module Flags {ℓ : Level} {S V E : Type ℓ}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ)
  (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Tables = TableSetup.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (whole; module Whole; module Cap; module Split; module Caps; module Colored; module PerimeterTable)
  module Whole = Tables.Whole using (Vertex; Edge; Triangle; source; target)

  module Colored {N A Z : Type ℓ} (setA : isSet A) (setZ : isSet Z)
    (setV : isSet Whole.Vertex) (one : isGroupoid Tables.Caps.Whole.Union)
    (color : Whole.Vertex → Labels N A Z)
    (adj : (e : Whole.Edge) → Adjacent (color (Whole.source e)) (color (Whole.target e)))
    (normal : Whole.Triangle → N) (axis : Whole.Triangle → A) (diag : Whole.Triangle → Z)
    (bounds : (t : Whole.Triangle) (k : Rank)
      → Bound (normal t) (axis t) (diag t) (color (rank-vertex Tables.Split.total-presentation t k))) where
    module CircleTables = Tables.Colored setA setZ color adj normal axis diag bounds
      using (module Face)
    module CircleColor = B.Tables.Colored Perimeter.diagram Tables.whole setA setZ color adj
      using (graph; radius; center; Allowed)
    module Curves = Comparison.Tables.Colored Tables.whole setA setZ color adj
      using (module Curves)
    module CapColor (s : S) = B.Tables.Colored (Tables.Cap.cap s) Tables.whole setA setZ color adj
      using (radius)

    module At (choice : Choice) (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s)
        → CircleColor.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v)))
      (center-path : (s : S) (t : T s) → choose choice (axis (s , t)) (diag (s , t)) ≡ pole s) where
      radial : (s : S) (x : Tables.Caps.Cap.Union s)
        → CircleColor.graph (Tables.Caps.include-cap-graph s x) ≡ CircleColor.center (pole s)
      radial s = CapColor.radius s (Tables.Cap.cap-full s) (pole s) (ok s)

      module Face (s : S) (t : T s) where
        module Face = CircleTables.Face s t
          using (physical; circle; on-circle; same; trace-calibration; module Raw; module Triangle; module Boundary; module Common)
        module RawTriangle = Tables.Cap.Face.Triangle s t using (table; on-circle)
        module MarkColor = B.Tables.Colored Face.Common.marked Tables.whole setA setZ color adj
          using (radius)
        selected = choose choice (axis (s , t)) (diag (s , t))
        marks : (v : Face.Common.Mark.Nodes)
          → CircleColor.Allowed selected (color (v .fst))
        marks v = allow-choice choice (axis (s , t)) (diag (s , t)) (color (v .fst))
          (v .snd .fst) (v .snd .snd)
        marked-radius = MarkColor.radius Face.Common.full selected marks
        raw-radius : (z : Circle.S¹)
          → CircleColor.graph (Face.Raw.circle z) ≡ CircleColor.center (pole s)
        raw-radius z = radial s (Tables.Split.CapFlag.boundary s (t , z))
        physical-radius : (z : Circle.S¹)
          → CircleColor.graph (Face.circle z) ≡ CircleColor.center selected
        physical-radius z = cong CircleColor.graph (sym (Face.Boundary.boundary-agreement z))
          ∙ marked-radius (Face.Boundary.boundary z)
        raw-allowed : (v : Perimeter.Corner {ℓ})
          → CircleColor.Allowed (pole s) (color (F.vertices (Face.Raw.full .fst) v))
        raw-allowed v = ok s (F.vertices RawTriangle.table v)
        physical-allowed : (v : Perimeter.Corner {ℓ})
          → CircleColor.Allowed selected (color (F.vertices (Face.physical .fst) v))
        physical-allowed v = marks (F.vertices Face.Triangle.table v)
        module RawRestriction = Restrict.Restriction setA setZ Perimeter.diagram (Tables.Cap.cap s)
          Tables.whole setV color adj (Tables.Cap.cap-full s) RawTriangle.table (pole s) (ok s)
          using (restriction)
        module PhysicalRestriction = Restrict.Restriction setA setZ Perimeter.diagram Face.Common.marked
          Tables.whole setV color adj Face.Common.full Face.Triangle.table selected marks
          using (restriction)

        raw-read : (z : Circle.S¹)
          → cong CircleColor.graph (Face.Raw.on-circle z) ∙ raw-radius z
            ≡ CircleColor.radius Face.Raw.full (pole s) raw-allowed (Perimeter.tour z)
        raw-read z = Square→compPath
            (λ i j → radial s (RawTriangle.on-circle z i) j)
          ∙ sym (rUnit (radial s (F.realize RawTriangle.table (Perimeter.tour z))))
          ∙ RawRestriction.restriction one (Perimeter.tour z)

        private
          cancel : {a b c d : Space N A Z} (p : a ≡ b) (q : b ≡ c) (r : b ≡ d)
            → (p ∙ q) ∙ (sym q ∙ r) ≡ p ∙ r
          cancel p q r = sym (assoc p q (sym q ∙ r))
            ∙ cong (p ∙_) (assoc q (sym q) r
              ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r))
        physical-read : (z : Circle.S¹)
          → cong CircleColor.graph (Face.on-circle z) ∙ physical-radius z
            ≡ CircleColor.radius Face.physical selected physical-allowed (Perimeter.tour z)
        physical-read z = cong (_∙ physical-radius z)
            (cong-∙ CircleColor.graph (cong Face.Common.Mark.forget (Face.Triangle.on-circle z))
              (Face.Boundary.boundary-agreement z))
          ∙ cancel (cong CircleColor.graph (cong Face.Common.Mark.forget (Face.Triangle.on-circle z)))
              (cong CircleColor.graph (Face.Boundary.boundary-agreement z))
              (marked-radius (Face.Boundary.boundary z))
          ∙ Square→compPath (λ i j → marked-radius (Face.Triangle.on-circle z i) j)
          ∙ sym (rUnit (marked-radius (F.realize Face.Triangle.table (Perimeter.tour z))))
          ∙ PhysicalRestriction.restriction one (Perimeter.tour z)

        module Compare = Curves.Curves Face.Raw.full Face.physical (Face.same setV)
          (pole s) selected (center-path s t) raw-allowed physical-allowed
          Face.Raw.circle Face.circle Face.Raw.on-circle Face.on-circle raw-radius physical-radius raw-read physical-read
          using (reads)
        radial-comparison : (z : Circle.S¹)
          → cong CircleColor.graph (sym (Tables.Split.boundary-image s t z))
              ∙ (physical-radius z ∙ cong CircleColor.center (center-path s t)) ≡ raw-radius z
        radial-comparison z = cong
            (λ p → cong CircleColor.graph p ∙ (physical-radius z ∙ cong CircleColor.center (center-path s t)))
            (sym (Face.trace-calibration setV one z))
          ∙ Compare.reads z
