{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObservedDrawingRelabel where

-- The complete chamber drawings, including their attaching-circle
-- coherences, are natural under the retained presentation relabelling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.BS3.Physical.ObservedChamberDrawings as Drawing
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments
open import SyntheticGeometry.BS3.Physical.FlagRanks

module Colored {ℓ : Level} (N A D : Type ℓ)
  (setN : isSet N) (setA : isSet A) (setD : isSet D) where
  record Data (P : F.Presentation ℓ) : Type ℓ where
    open F.Presentation P
    field
      color : Vertex → Labels N A D
      adjacent : (e : Edge) → Adjacent (color (source e)) (color (target e))
      normal : Triangle → N
      axial : Triangle → A
      diagonal : Triangle → D
      bounded : (t : Triangle) (k : Rank)
        → Bound (normal t) (axial t) (diagonal t) (color (rank-vertex P t k))
  open Data

  axial-drawing : (P : F.Presentation ℓ) → Data P → F.Realization P → Space N A D
  axial-drawing P c = Drawing.Flag.axial-drawing P setA setD
    (color c) (adjacent c) (normal c) (axial c) (diagonal c) (bounded c)
  diagonal-drawing : (P : F.Presentation ℓ) → Data P → F.Realization P → Space N A D
  diagonal-drawing P c = Drawing.Flag.diagonal-drawing P setA setD
    (color c) (adjacent c) (normal c) (axial c) (diagonal c) (bounded c)

  private
    bound-prop : (n : N) (a : A) (d : D) (z : Labels N A D) → isProp (Bound n a d z)
    bound-prop n a d (inl m) = setN m n
    bound-prop n a d (inr (inl b)) = setA b a
    bound-prop n a d (inr (inr e)) = setD e d

  module Relabel {P Q : F.Presentation ℓ} (r : F.Relabelling P Q)
    (set-vertices : isSet (F.Presentation.Vertex P)) (old : Data P) (new : Data Q)
    (colors : (v : F.Presentation.Vertex P) → color old v ≡ color new (F.Relabelling.vertices r .fst v))
    (normals : (t : F.Presentation.Triangle P) → normal old t ≡ normal new (F.Relabelling.triangles r .fst t))
    (axes : (t : F.Presentation.Triangle P) → axial old t ≡ axial new (F.Relabelling.triangles r .fst t))
    (diagonals : (t : F.Presentation.Triangle P) → diagonal old t ≡ diagonal new (F.Relabelling.triangles r .fst t)) where
    path = F.presentation-path r set-vertices
    color-path : PathP (λ i → F.Presentation.Vertex (path i) → Labels N A D) (color old) (color new)
    color-path = ua→ colors
    normal-path : PathP (λ i → F.Presentation.Triangle (path i) → N) (normal old) (normal new)
    normal-path = ua→ normals
    axial-path : PathP (λ i → F.Presentation.Triangle (path i) → A) (axial old) (axial new)
    axial-path = ua→ axes
    diagonal-path : PathP (λ i → F.Presentation.Triangle (path i) → D) (diagonal old) (diagonal new)
    diagonal-path = ua→ diagonals
    data-path : PathP (λ i → Data (path i)) old new
    color (data-path i) = color-path i
    normal (data-path i) = normal-path i
    axial (data-path i) = axial-path i
    diagonal (data-path i) = diagonal-path i
    adjacent (data-path i) = isProp→PathP
      (λ i → isPropΠ λ e → adjacent-prop setN setA setD
        (color-path i (F.Presentation.source (path i) e)) (color-path i (F.Presentation.target (path i) e)))
      (adjacent old) (adjacent new) i
    bounded (data-path i) = isProp→PathP
      (λ i → isPropΠ λ t → isPropΠ λ k → bound-prop
        (normal-path i t) (axial-path i t) (diagonal-path i t)
        (color-path i (rank-vertex (path i) t k))) (bounded old) (bounded new) i

    abstract
      axial-naturality : (x : F.Realization P)
        → axial-drawing Q new (F.relabel-realization r set-vertices .fst x) ≡ axial-drawing P old x
      axial-naturality x i = axial-drawing (path (~ i)) (data-path (~ i))
        (transport-filler (cong F.Realization path) x (~ i))
      diagonal-naturality : (x : F.Realization P)
        → diagonal-drawing Q new (F.relabel-realization r set-vertices .fst x) ≡ diagonal-drawing P old x
      diagonal-naturality x i = diagonal-drawing (path (~ i)) (data-path (~ i))
        (transport-filler (cong F.Realization path) x (~ i))
