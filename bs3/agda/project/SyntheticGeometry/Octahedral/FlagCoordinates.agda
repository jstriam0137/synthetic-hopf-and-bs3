{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.FlagCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false; true; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isSet⊎)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates
open S using (Axis; x₀; x₁; x₂; OtherAxis)

module Signed {ℓ : Level} (I : Type ℓ) (L : I → Type ℓ) where
  open S.Incidence I L

  CornerEdge : Type ℓ
  CornerEdge = Σ[ e ∈ Edge ] OtherAxis I (fst e)
  FaceAxis : Type ℓ
  FaceAxis = Face × I
  Edges : Type ℓ
  Edges = CornerEdge ⊎ (FaceAxis ⊎ FaceAxis)
  Triangles : Type ℓ
  Triangles = Σ[ fm ∈ FaceAxis ] OtherAxis I (snd fm)

  source : Edges → Vertex
  source (inl ((m , w) , j)) = inl (fst j , w j)
  source (inr (inl (f , m))) = inr (inl (m , edge-in-face f m))
  source (inr (inr (f , j))) = inl (j , f j)
  target : Edges → Vertex
  target (inl (e , j)) = inr (inl e)
  target (inr (inl (f , m))) = inr (inr f)
  target (inr (inr (f , j))) = inr (inr f)

  presentation : P.Presentation ℓ
  P.Presentation.Vertex presentation = Vertex
  P.Presentation.Edge presentation = Edges
  P.Presentation.Triangle presentation = Triangles
  P.Presentation.source presentation = source
  P.Presentation.target presentation = target
  P.Presentation.first presentation ((f , m) , j) =
    inl ((m , edge-in-face f m) , j)
  P.Presentation.last presentation (fm , j) = inr (inl fm)
  P.Presentation.long presentation ((f , m) , j) = inr (inr (f , fst j))
  P.Presentation.endpoint₀₁ presentation t = refl
  P.Presentation.endpoint₁₂ presentation t = refl
  P.Presentation.endpoint₂₃ presentation t = refl

  ConeRealization : Type ℓ
  ConeRealization = P.Realization presentation

Bits : Type
Bits = Bool × Bool × Bool

paint : Bits → FaceSigns
paint = Iso.fun face-Iso

data VertexLabel : Type where
  corner : Axis → Bool → VertexLabel
  midpoint : Axis → Bool → Bool → VertexLabel
  facepoint : Bits → VertexLabel

data EdgeLabel : Type where
  corner-mid : Axis → Bool → Bool → Bool → EdgeLabel
  mid-face : Bits → Axis → EdgeLabel
  corner-face : Bits → Axis → EdgeLabel

data TriangleLabel : Type where
  flag : Bits → Axis → Bool → TriangleLabel

module Standard = Signed Axis (λ _ → Bool)

label-vertex : VertexLabel → S.Incidence.Vertex Axis (λ _ → Bool)
label-vertex (corner j b) = inl (j , b)
label-vertex (midpoint m a b) = inr (inl (m , edge-signs m a b))
label-vertex (facepoint f) = inr (inr (paint f))

unlabel-vertex : S.Incidence.Vertex Axis (λ _ → Bool) → VertexLabel
unlabel-vertex (inl (j , b)) = corner j b
unlabel-vertex (inr (inl (m , w))) = midpoint m (w (other m false)) (w (other m true))
unlabel-vertex (inr (inr f)) = facepoint (Iso.inv face-Iso f)

vertex-section : (v : S.Incidence.Vertex Axis (λ _ → Bool))
  → label-vertex (unlabel-vertex v) ≡ v
vertex-section (inl (j , b)) = refl
vertex-section (inr (inl (m , w))) i = inr (inl (m , edge-eta m w i))
vertex-section (inr (inr f)) i = inr (inr (face-eta f i))
vertex-retraction : (v : VertexLabel) → unlabel-vertex (label-vertex v) ≡ v
vertex-retraction (corner j b) = refl
vertex-retraction (midpoint x₀ a b) = refl
vertex-retraction (midpoint x₁ a b) = refl
vertex-retraction (midpoint x₂ a b) = refl
vertex-retraction (facepoint f) = refl

vertex-equiv : VertexLabel ≃ S.Incidence.Vertex Axis (λ _ → Bool)
vertex-equiv = isoToEquiv (iso label-vertex unlabel-vertex vertex-section vertex-retraction)

label-edge : EdgeLabel → Standard.Edges
label-edge (corner-mid m a b side) = inl ((m , edge-signs m a b) , other m side)
label-edge (mid-face f m) = inr (inl (paint f , m))
label-edge (corner-face f j) = inr (inr (paint f , j))
unlabel-edge : Standard.Edges → EdgeLabel
unlabel-edge (inl ((m , w) , j)) = corner-mid m
  (w (other m false)) (w (other m true)) (other-index m j)
unlabel-edge (inr (inl (f , m))) = mid-face (Iso.inv face-Iso f) m
unlabel-edge (inr (inr (f , j))) = corner-face (Iso.inv face-Iso f) j

edge-section : (e : Standard.Edges) → label-edge (unlabel-edge e) ≡ e
edge-section (inl ((m , w) , j)) i = inl ((m , edge-eta m w i) , other-retraction m j i)
edge-section (inr (inl (f , m))) i = inr (inl (face-eta f i , m))
edge-section (inr (inr (f , j))) i = inr (inr (face-eta f i , j))
edge-retraction : (e : EdgeLabel) → unlabel-edge (label-edge e) ≡ e
edge-retraction (corner-mid x₀ a b false) = refl
edge-retraction (corner-mid x₀ a b true) = refl
edge-retraction (corner-mid x₁ a b false) = refl
edge-retraction (corner-mid x₁ a b true) = refl
edge-retraction (corner-mid x₂ a b false) = refl
edge-retraction (corner-mid x₂ a b true) = refl
edge-retraction (mid-face f m) = refl
edge-retraction (corner-face f j) = refl

edge-equiv : EdgeLabel ≃ Standard.Edges
edge-equiv = isoToEquiv (iso label-edge unlabel-edge edge-section edge-retraction)

label-triangle : TriangleLabel → Standard.Triangles
label-triangle (flag f m side) = (paint f , m) , other m side
unlabel-triangle : Standard.Triangles → TriangleLabel
unlabel-triangle ((f , m) , j) = flag (Iso.inv face-Iso f) m (other-index m j)
triangle-section : (t : Standard.Triangles) → label-triangle (unlabel-triangle t) ≡ t
triangle-section ((f , m) , j) i = (face-eta f i , m) , other-retraction m j i
triangle-retraction : (t : TriangleLabel) → unlabel-triangle (label-triangle t) ≡ t
triangle-retraction (flag f x₀ false) = refl
triangle-retraction (flag f x₀ true) = refl
triangle-retraction (flag f x₁ false) = refl
triangle-retraction (flag f x₁ true) = refl
triangle-retraction (flag f x₂ false) = refl
triangle-retraction (flag f x₂ true) = refl

triangle-equiv : TriangleLabel ≃ Standard.Triangles
triangle-equiv = isoToEquiv (iso label-triangle unlabel-triangle triangle-section triangle-retraction)

source-label : EdgeLabel → VertexLabel
source-label (corner-mid m a b side) = corner (fst (other m side)) (choose a b side)
source-label (mid-face f m) = midpoint m (paint f (fst (other m false))) (paint f (fst (other m true)))
source-label (corner-face f j) = corner j (paint f j)
target-label : EdgeLabel → VertexLabel
target-label (corner-mid m a b side) = midpoint m a b
target-label (mid-face f m) = facepoint f
target-label (corner-face f j) = facepoint f
first-label : TriangleLabel → EdgeLabel
first-label (flag f m side) = corner-mid m
  (paint f (fst (other m false))) (paint f (fst (other m true))) side
last-label : TriangleLabel → EdgeLabel
last-label (flag f m side) = mid-face f m
long-label : TriangleLabel → EdgeLabel
long-label (flag f m side) = corner-face f (fst (other m side))

label-endpoint₀₁ : (t : TriangleLabel) → source-label (first-label t) ≡ source-label (long-label t)
label-endpoint₀₁ (flag f m false) = refl
label-endpoint₀₁ (flag f m true) = refl

coordinate-presentation : P.Presentation ℓ-zero
P.Presentation.Vertex coordinate-presentation = VertexLabel
P.Presentation.Edge coordinate-presentation = EdgeLabel
P.Presentation.Triangle coordinate-presentation = TriangleLabel
P.Presentation.source coordinate-presentation = source-label
P.Presentation.target coordinate-presentation = target-label
P.Presentation.first coordinate-presentation = first-label
P.Presentation.last coordinate-presentation = last-label
P.Presentation.long coordinate-presentation = long-label
P.Presentation.endpoint₀₁ coordinate-presentation = label-endpoint₀₁
P.Presentation.endpoint₁₂ coordinate-presentation (flag f m side) = refl
P.Presentation.endpoint₂₃ coordinate-presentation (flag f m side) = refl

source-natural : (e : EdgeLabel) → label-vertex (source-label e) ≡ Standard.source (label-edge e)
source-natural (corner-mid x₀ a b false) = refl
source-natural (corner-mid x₀ a b true) = refl
source-natural (corner-mid x₁ a b false) = refl
source-natural (corner-mid x₁ a b true) = refl
source-natural (corner-mid x₂ a b false) = refl
source-natural (corner-mid x₂ a b true) = refl
source-natural (mid-face f m) i = inr (inl (m , edge-eta m (λ j → paint f (fst j)) i))
source-natural (corner-face f j) = refl

coordinate-relabelling : P.Relabelling coordinate-presentation Standard.presentation
P.Relabelling.vertices coordinate-relabelling = vertex-equiv
P.Relabelling.edges coordinate-relabelling = edge-equiv
P.Relabelling.triangles coordinate-relabelling = triangle-equiv
P.Relabelling.source-natural coordinate-relabelling = source-natural
P.Relabelling.target-natural coordinate-relabelling (corner-mid m a b side) = refl
P.Relabelling.target-natural coordinate-relabelling (mid-face f m) = refl
P.Relabelling.target-natural coordinate-relabelling (corner-face f j) = refl
P.Relabelling.first-natural coordinate-relabelling (flag f m side) i =
  inl ((m , edge-eta m (λ j → paint f (fst j)) i) , other m side)
P.Relabelling.last-natural coordinate-relabelling (flag f m side) = refl
P.Relabelling.long-natural coordinate-relabelling (flag f m side) = refl

axis-code : Axis → Bool × Bool
axis-code x₀ = false , false
axis-code x₁ = false , true
axis-code x₂ = true , false
axis-decode : Bool × Bool → Axis
axis-decode (false , false) = x₀
axis-decode (false , true) = x₁
axis-decode (true , b) = x₂
axis-retraction : (i : Axis) → axis-decode (axis-code i) ≡ i
axis-retraction x₀ = refl
axis-retraction x₁ = refl
axis-retraction x₂ = refl
isSetAxis : isSet Axis
isSetAxis = isOfHLevelRetract 2 axis-code axis-decode axis-retraction (isSet× isSetBool isSetBool)

set-standard-vertices : isSet (S.Incidence.Vertex Axis (λ _ → Bool))
set-standard-vertices = isSet⊎ (isSetΣ isSetAxis (λ _ → isSetBool))
  (isSet⊎ (isSetΣ isSetAxis (λ _ → isSetΠ λ _ → isSetBool))
    (isSetΠ λ _ → isSetBool))

set-vertex-labels : isSet VertexLabel
set-vertex-labels = isOfHLevelRespectEquiv 2 (invEquiv vertex-equiv) set-standard-vertices

coordinate-presentation-path : coordinate-presentation ≡ Standard.presentation
coordinate-presentation-path = P.presentation-path coordinate-relabelling set-vertex-labels

coordinate-realization-equiv : P.Realization coordinate-presentation ≃ Standard.ConeRealization
coordinate-realization-equiv = P.relabel-realization coordinate-relabelling set-vertex-labels

coordinate-chamber-beta : (t : TriangleLabel)
  → transport (cong P.Presentation.Triangle coordinate-presentation-path) t ≡ label-triangle t
coordinate-chamber-beta = P.relabel-triangle-beta coordinate-relabelling set-vertex-labels
