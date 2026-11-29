{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObservedMarkedRelabel where

-- Naturality of the complete observed drawings at specified colored
-- vertices, with the exact retained relabel-vertex-beta path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (isSet⊎)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel as Draw
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
import SyntheticGeometry.BS3.Physical.MarkedParameterNaturality as Nat
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Colored {ℓ : Level} (N A D : Type ℓ)
  (setN : isSet N) (setA : isSet A) (setD : isSet D) where
  module Data = Draw.Colored N A D setN setA setD
    using (Data; module Data; axial-drawing; diagonal-drawing; module Relabel)
  open Data.Data renaming (diagonal to diagonal-label)
  set-labels : isSet (Labels N A D)
  set-labels = isSet⊎ setN (isSet⊎ setA setD)

  module Points (I : Type ℓ) (target : I → Labels N A D) where
    Parameters : Type (ℓ-suc ℓ)
    Parameters = Σ[ p ∈ F.Presentation ℓ ] Σ[ d ∈ Data.Data p ]
      Σ[ src ∈ (I → F.Presentation.Vertex p) ] ((v : I) → color d (src v) ≡ target v)
    object : Parameters → Type ℓ
    object k = F.Realization (k .fst)
    start : (k : Parameters) → I → object k
    start k v = F.realization-vertex (k .snd .snd .fst v)
    axis diagonal : (k : Parameters) → object k → Space N A D
    axis k = Data.axial-drawing (k .fst) (k .snd .fst)
    diagonal k = Data.diagonal-drawing (k .fst) (k .snd .fst)
    axis-mark : (k : Parameters) (v : I) → axis k (start k v) ≡ ray (target v)
    axis-mark k v = cong ray (k .snd .snd .snd v)
    diagonal-mark : (k : Parameters) (v : I) → diagonal k (start k v) ≡ ray (target v)
    diagonal-mark k v = cong ray (k .snd .snd .snd v)
    module Axis = Nat.Family Parameters object I (Space N A D) start (ray ∘ target) axis axis-mark
      using (module Along)
    module Diagonal = Nat.Family Parameters object I (Space N A D) start (ray ∘ target) diagonal diagonal-mark
      using (module Along)

  module Relabel {P Q : F.Presentation ℓ} (r : F.Relabelling P Q)
    (set-vertices : isSet (F.Presentation.Vertex P)) (old : Data.Data P) (new : Data.Data Q)
    (colors : (v : F.Presentation.Vertex P) → color old v ≡ color new (F.Relabelling.vertices r .fst v))
    (normals : (t : F.Presentation.Triangle P) → normal old t ≡ normal new (F.Relabelling.triangles r .fst t))
    (axes : (t : F.Presentation.Triangle P) → axial old t ≡ axial new (F.Relabelling.triangles r .fst t))
    (diagonals : (t : F.Presentation.Triangle P) → diagonal-label old t ≡ diagonal-label new (F.Relabelling.triangles r .fst t)) where
    module Natural = Data.Relabel r set-vertices old new colors normals axes diagonals
      using (path; data-path; color-path)
    module Marks (I : Type ℓ) (src : I → F.Presentation.Vertex P) (target : I → Labels N A D)
      (old-mark : (v : I) → color old (src v) ≡ target v)
      (new-mark : (v : I) → color new (F.Relabelling.vertices r .fst (src v)) ≡ target v) where
      module Marked = Points I target using (Parameters; module Axis; module Diagonal)
      old-data new-data : Marked.Parameters
      old-data = P , old , src , old-mark
      new-data = Q , new , F.Relabelling.vertices r .fst ∘ src , new-mark
      parameters-path : old-data ≡ new-data
      parameters-path i = Natural.path i , Natural.data-path i ,
        (λ v → ua-gluePt (F.Relabelling.vertices r) i (src v)) ,
        isProp→PathP (λ i → isPropΠ λ v → set-labels
          (Natural.color-path i (ua-gluePt (F.Relabelling.vertices r) i (src v))) (target v)) old-mark new-mark i

      axis : M.Compare
        (M.pre (F.relabel-realization r set-vertices .fst)
          (λ v → F.relabel-vertex-beta r set-vertices (src v))
          (Data.axial-drawing Q new , λ v → cong ray (new-mark v)))
        (Data.axial-drawing P old , λ v → cong ray (old-mark v))
      axis = Marked.Axis.Along.marked parameters-path
      diagonal : M.Compare
        (M.pre (F.relabel-realization r set-vertices .fst)
          (λ v → F.relabel-vertex-beta r set-vertices (src v))
          (Data.diagonal-drawing Q new , λ v → cong ray (new-mark v)))
        (Data.diagonal-drawing P old , λ v → cong ray (old-mark v))
      diagonal = Marked.Diagonal.Along.marked parameters-path
