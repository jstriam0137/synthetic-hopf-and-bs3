{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SplitDrawings where

-- Glue the calibrated full circle radii into the native two-dimensional
-- filling.  Its value and the entire comparison at every graph vertex
-- are retained, so the final chart comparison remains marked.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.S1 as Circle
import Cubical.HITs.Pushout as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SplitCapTables as TableSetup
import SyntheticGeometry.BS3.Physical.SplitCapRadii as Radii
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as B
import SyntheticGeometry.BS3.Physical.TrianglePerimeter as Perimeter
import SyntheticGeometry.BS3.Physical.RawDrawingReindex as Reindex
import SyntheticGeometry.BS3.Physical.GluedDrawings as Glue
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Flags {ℓ : Level} {S V E : Type ℓ}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ)
  (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Tables = TableSetup.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
    using (whole; module Whole; module Split; module Caps)
  module Whole = Tables.Whole using (Vertex; Edge; Triangle; source; target)
  module Radial = Radii.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ using (module Colored)

  module Colored {N A Z : Type ℓ} (setA : isSet A) (setZ : isSet Z)
    (setV : isSet Whole.Vertex) (one : isGroupoid Tables.Caps.Whole.Union)
    (color : Whole.Vertex → Labels N A Z)
    (adj : (e : Whole.Edge) → Adjacent (color (Whole.source e)) (color (Whole.target e)))
    (normal : Whole.Triangle → N) (axis : Whole.Triangle → A) (diag : Whole.Triangle → Z)
    (bounds : (t : Whole.Triangle) (k : Rank)
      → Bound (normal t) (axis t) (diag t) (color (rank-vertex Tables.Split.total-presentation t k))) where
    module Raw = Reindex.Flags {Y = Space N A Z} l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
      using (module Filling; module Split)
    module R = Radial.Colored setA setZ setV one color adj normal axis diag bounds using (module At)
    module Color = B.Tables.Colored Perimeter.diagram Tables.whole setA setZ color adj using (graph; center; Allowed)
    graph : P.Graph Tables.Split.total-presentation → Space N A Z
    graph = Color.graph ∘ Tables.Split.WholeFlag.forget
    module Glued = Glue.Faces (P.boundary-map Tables.Split.total-presentation) graph using (filling; module Comparison)

    module At (choice : Radii.Choice) (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s) → Color.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v)))
      (center-path : (s : S) (t : T s) → Radii.choose choice (axis (s , t)) (diag (s , t)) ≡ pole s) where
      module Faces = R.At choice pole ok center-path using (radial; module Face)
      module Native = Raw.Filling Color.graph (Color.center ∘ pole) Faces.radial
        using (raw; sorted; radius; comparison)
      center : Whole.Triangle → Space N A Z
      center t = Color.center (Radii.choose choice (axis t) (diag t))
      boundary-radius : (t : Whole.Triangle) (z : Circle.S¹)
        → graph (P.boundary-map Tables.Split.total-presentation (t , z)) ≡ center t
      boundary-radius (s , t) z = cong Color.graph (Tables.Split.WholeFlag.forget-boundary ((s , t) , z))
        ∙ Faces.Face.physical-radius s t z
      observed : P.Realization Tables.Split.total-presentation → Space N A Z
      observed = Glued.filling center boundary-radius
      between : (t : Whole.Triangle) → Color.center (pole (fst t)) ≡ center t
      between (s , t) = sym (cong Color.center (center-path s t))

      private
        uncancel : {Y : Type ℓ} {x y z : Y} (p : x ≡ y) (q : x ≡ z) (r : y ≡ z)
          → sym p ∙ q ≡ r → p ∙ r ≡ q
        uncancel p q r h = cong (p ∙_) (sym h)
          ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
        small : (s : S) (t : T s) (z : Circle.S¹)
          → cong Color.graph (Tables.Split.boundary-image s t z) ∙ Faces.Face.raw-radius s t z
            ≡ Faces.Face.physical-radius s t z ∙ cong Color.center (center-path s t)
        small s t z = uncancel (cong Color.graph (Tables.Split.boundary-image s t z))
          (Faces.Face.physical-radius s t z ∙ cong Color.center (center-path s t))
          (Faces.Face.raw-radius s t z) (Faces.Face.radial-comparison s t z)
        outer : (s : S) (t : T s) (z : Circle.S¹)
          → Native.radius (s , t) z ≡ boundary-radius (s , t) z ∙ cong Color.center (center-path s t)
        outer s t z = cong (_∙ Faces.Face.raw-radius s t z)
            (cong-∙ Color.graph (Tables.Split.WholeFlag.forget-boundary ((s , t) , z))
              (Tables.Split.boundary-image s t z))
          ∙ sym (assoc (cong Color.graph (Tables.Split.WholeFlag.forget-boundary ((s , t) , z)))
              (cong Color.graph (Tables.Split.boundary-image s t z)) (Faces.Face.raw-radius s t z))
          ∙ cong (cong Color.graph (Tables.Split.WholeFlag.forget-boundary ((s , t) , z)) ∙_) (small s t z)
          ∙ assoc (cong Color.graph (Tables.Split.WholeFlag.forget-boundary ((s , t) , z)))
              (Faces.Face.physical-radius s t z) (cong Color.center (center-path s t))
      shared : (t : Whole.Triangle) (z : Circle.S¹)
        → Native.radius t z ∙ between t ≡ boundary-radius t z
      shared (s , t) z = cong (_∙ between (s , t)) (outer s t z)
        ∙ sym (assoc (boundary-radius (s , t) z) (cong Color.center (center-path s t)) (between (s , t)))
        ∙ cong (boundary-radius (s , t) z ∙_) (rCancel (cong Color.center (center-path s t)))
        ∙ sym (rUnit (boundary-radius (s , t) z))
      module Compare = Glued.Comparison (Color.center ∘ pole ∘ fst) center
        Native.radius boundary-radius between shared using (homotopy)
      comparison : (x : P.Realization Tables.Split.total-presentation)
        → Native.raw (Raw.Split.whole-to-raw .fst x) ≡ observed x
      comparison x = Native.comparison x ∙ Compare.homotopy x
      at-vertex : (v : Whole.Vertex) → comparison (P.realization-vertex v) ≡ refl
      at-vertex v = sym (rUnit refl)
      marked : {ℓI : Level} {I : Type ℓI} (src : I → Whole.Vertex) (dest : I → Space N A Z)
        (mark : (v : I) → ray (color (src v)) ≡ dest v)
        → M.Compare {src = P.realization-vertex ∘ src} {dst = dest}
          (Native.raw ∘ Raw.Split.whole-to-raw .fst , mark) (observed , mark)
      marked src dest mark = comparison , λ v → cong (_∙ mark v) (at-vertex (src v)) ∙ sym (lUnit (mark v))
