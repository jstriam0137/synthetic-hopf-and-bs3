{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SplitDrawingReadback where

-- The sorted filling is the literal original observed chamber drawing,
-- retaining both full attaching-circle paths and every vertex mark.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SplitDrawings as Fill
import SyntheticGeometry.BS3.Physical.SplitCapRadii as R
import SyntheticGeometry.BS3.Physical.SplitCapTables as TablesCore
import SyntheticGeometry.BS3.Physical.ObservedChamberDrawings as O
import SyntheticGeometry.BS3.Physical.ThreeRayCones as C
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Flags {S V E : Type}
  (l r : E → V) (X D : S → Type) (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type) (e₀ e₁ e₂ : (s : S) → T s → E ⊎ D s)
  (p₀₁ : (s : S) (t : T s) → G.FilterGraph.start l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₂ s t))
  (p₁₂ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₀ s t) ≡ G.FilterGraph.start l r (a s) (b s) (e₁ s t))
  (p₂₃ : (s : S) (t : T s) → G.FilterGraph.finish l r (a s) (b s) (e₁ s t) ≡ G.FilterGraph.finish l r (a s) (b s) (e₂ s t)) where
  module Tables = TablesCore.Flags l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ using (module Whole; module Caps; module Split)
  module Colored {N A Z : Type} (setA : isSet A) (setZ : isSet Z)
    (setV : isSet Tables.Whole.Vertex) (one : isGroupoid Tables.Caps.Whole.Union)
    (color : Tables.Whole.Vertex → Labels N A Z)
    (adj : (e : Tables.Whole.Edge) → Adjacent (color (Tables.Whole.source e)) (color (Tables.Whole.target e)))
    (normal : Tables.Whole.Triangle → N) (axis : Tables.Whole.Triangle → A) (diag : Tables.Whole.Triangle → Z)
    (bounds : (t : Tables.Whole.Triangle) (k : Rank)
      → Bound (normal t) (axis t) (diag t) (color (rank-vertex Tables.Split.total-presentation t k))) where
    module Drawing = Fill.Flags.Colored l r X D a b T e₀ e₁ e₂ p₀₁ p₁₂ p₂₃
      setA setZ setV one color adj normal axis diag bounds using (module At)
    module Original = O.Flag Tables.Split.total-presentation setA setZ color adj normal axis diag bounds
      using (axial-drawing; diagonal-drawing)
    module Axial (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s) → C.Coordinates.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v)))
      (centers : (s : S) (t : T s) → R.choose R.axial (axis (s , t)) (diag (s , t)) ≡ pole s) where
      module Sorted = Drawing.At R.axial pole ok centers using (observed)
      abstract
        same : Original.axial-drawing ≡ Sorted.observed
        same = refl
        marked : {I : Type} (src : I → Tables.Whole.Vertex) (target : I → Space N A Z)
          (marks : (v : I) → ray (color (src v)) ≡ target v)
          → M.Compare {src = F.realization-vertex ∘ src} {dst = target}
              (Original.axial-drawing , marks) (Sorted.observed , marks)
        marked src target marks = M.from-path refl
    module Diagonal (pole : S → A ⊎ Z)
      (ok : (s : S) (v : V ⊎ X s) → C.Coordinates.Allowed (pole s) (color (Tables.Caps.VertexSeeds.number-seed s v)))
      (centers : (s : S) (t : T s) → R.choose R.diagonal (axis (s , t)) (diag (s , t)) ≡ pole s) where
      module Sorted = Drawing.At R.diagonal pole ok centers using (observed)
      abstract
        same : Original.diagonal-drawing ≡ Sorted.observed
        same = refl
        marked : {I : Type} (src : I → Tables.Whole.Vertex) (target : I → Space N A Z)
          (marks : (v : I) → ray (color (src v)) ≡ target v)
          → M.Compare {src = F.realization-vertex ∘ src} {dst = target}
              (Original.diagonal-drawing , marks) (Sorted.observed , marks)
        marked src target marks = M.from-path refl
