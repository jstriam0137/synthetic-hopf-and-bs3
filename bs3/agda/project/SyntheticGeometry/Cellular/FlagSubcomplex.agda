{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FlagSubcomplex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; isSetBool)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.FlagPresentation as P

-- The full subcomplex contains exactly the retained vertices and every
-- original edge/chamber whose complete boundary vertices are retained.
module Subcomplex {ℓ : Level} (original : P.Presentation ℓ)
  (keep : P.Presentation.Vertex original → Bool) where
  open P.Presentation original

  Present : Vertex → Type
  Present v = keep v ≡ true

  present-prop : (v : Vertex) → isProp (Present v)
  present-prop v = isSetBool (keep v) true

  EdgePresent : Edge → Type
  EdgePresent e = Present (source e) × Present (target e)

  edge-prop : (e : Edge) → isProp (EdgePresent e)
  edge-prop e = isProp× (present-prop (source e)) (present-prop (target e))

  TrianglePresent : Triangle → Type
  TrianglePresent t = Present (source (first t)) ×
    (Present (target (first t)) × Present (target (last t)))

  triangle-prop : (t : Triangle) → isProp (TrianglePresent t)
  triangle-prop t = isProp× (present-prop (source (first t)))
    (isProp× (present-prop (target (first t))) (present-prop (target (last t))))

  Vertices : Type ℓ
  Vertices = Σ Vertex Present
  Edges : Type ℓ
  Edges = Σ Edge EdgePresent
  Triangles : Type ℓ
  Triangles = Σ Triangle TrianglePresent

  sub-source sub-target : Edges → Vertices
  sub-source (e , a , b) = source e , a
  sub-target (e , a , b) = target e , b

  sub-first sub-last sub-long : Triangles → Edges
  sub-first (t , a , b , c) = first t , a , b
  sub-last (t , a , b , c) = last t , subst Present (endpoint₁₂ t) b , c
  sub-long (t , a , b , c) = long t , subst Present (endpoint₀₁ t) a , subst Present (endpoint₂₃ t) c

  presentation : P.Presentation ℓ
  P.Presentation.Vertex presentation = Vertices
  P.Presentation.Edge presentation = Edges
  P.Presentation.Triangle presentation = Triangles
  P.Presentation.source presentation = sub-source
  P.Presentation.target presentation = sub-target
  P.Presentation.first presentation = sub-first
  P.Presentation.last presentation = sub-last
  P.Presentation.long presentation = sub-long
  P.Presentation.endpoint₀₁ presentation (t , a , b , c) = Σ≡Prop present-prop (endpoint₀₁ t)
  P.Presentation.endpoint₁₂ presentation (t , a , b , c) = Σ≡Prop present-prop (endpoint₁₂ t)
  P.Presentation.endpoint₂₃ presentation (t , a , b , c) = Σ≡Prop present-prop (endpoint₂₃ t)

  Realization : Type ℓ
  Realization = P.Realization presentation

  -- A labelled cell records its ambient image and the images of its boundary.
  -- Equalities of underlying labels lift uniquely through the membership proofs.
  module CellImages (Q : P.Presentation ℓ) where
    private module D = P.Presentation Q

    EdgeImage : (D.Vertex → Vertices) → D.Edge → Type ℓ
    EdgeImage v e = Σ[ i ∈ Edges ]
      ((fst (v (D.source e)) ≡ source (fst i)) × (fst (v (D.target e)) ≡ target (fst i)))

    TriangleImage : (D.Edge → Edges) → D.Triangle → Type ℓ
    TriangleImage e t = Σ[ i ∈ Triangles ]
      ((fst (e (D.first t)) ≡ first (fst i)) × (fst (e (D.last t)) ≡ last (fst i))
       × (fst (e (D.long t)) ≡ long (fst i)))
