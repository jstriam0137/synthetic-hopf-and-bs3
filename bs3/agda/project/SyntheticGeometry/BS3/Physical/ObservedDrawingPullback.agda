{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObservedDrawingPullback where

-- Pull the complete three-ray chamber data across the actual incidence
-- relabelling.  The resulting whole filling is calibrated by ordinary
-- univalence, including its original two-dimensional attaching cells.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel as Draw
open import SyntheticGeometry.BS3.Physical.FlagRanks
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Along {ℓ : Level} {P Q : F.Presentation ℓ} (r : F.Relabelling P Q)
  (N A D : Type ℓ) (setN : isSet N) (setA : isSet A) (setD : isSet D) where
  module Data = Draw.Colored N A D setN setA setD
    using (Data; module Data; axial-drawing; diagonal-drawing; module Relabel)
  open F.Relabelling r

  rank-natural : (t : F.Presentation.Triangle P) (k : Rank)
    → vertices .fst (rank-vertex P t k) ≡ rank-vertex Q (triangles .fst t) k
  rank-natural t corner = source-natural (F.Presentation.first P t)
    ∙ cong (F.Presentation.source Q) (first-natural t)
  rank-natural t middle = target-natural (F.Presentation.first P t)
    ∙ cong (F.Presentation.target Q) (first-natural t)
  rank-natural t face = target-natural (F.Presentation.last P t)
    ∙ cong (F.Presentation.target Q) (last-natural t)

  pull : Data.Data Q → Data.Data P
  Data.Data.color (pull d) = Data.Data.color d ∘ vertices .fst
  Data.Data.adjacent (pull d) e = subst2 Adjacent
    (sym (cong (Data.Data.color d) (source-natural e)))
    (sym (cong (Data.Data.color d) (target-natural e)))
    (Data.Data.adjacent d (edges .fst e))
  Data.Data.normal (pull d) = Data.Data.normal d ∘ triangles .fst
  Data.Data.axial (pull d) = Data.Data.axial d ∘ triangles .fst
  Data.Data.diagonal (pull d) = Data.Data.diagonal d ∘ triangles .fst
  Data.Data.bounded (pull d) t k = subst
    (Bound (Data.Data.normal d (triangles .fst t))
      (Data.Data.axial d (triangles .fst t)) (Data.Data.diagonal d (triangles .fst t)))
    (sym (cong (Data.Data.color d) (rank-natural t k)))
    (Data.Data.bounded d (triangles .fst t) k)

  module Compare (set-vertices : isSet (F.Presentation.Vertex P)) (d : Data.Data Q) where
    module Native = Data.Relabel r set-vertices (pull d) d
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl)
      using (axial-naturality; diagonal-naturality)
    axial : (x : F.Realization P)
      → Data.axial-drawing Q d (F.relabel-realization r set-vertices .fst x)
        ≡ Data.axial-drawing P (pull d) x
    axial = Native.axial-naturality
    diagonal : (x : F.Realization P)
      → Data.diagonal-drawing Q d (F.relabel-realization r set-vertices .fst x)
        ≡ Data.diagonal-drawing P (pull d) x
    diagonal = Native.diagonal-naturality
