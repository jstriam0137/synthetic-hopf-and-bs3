{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.NumericPresentation where

-- Numeric names are patterns for the existing coordinate labels. Reusing
-- that presentation removes a second copy of its incidence data and the
-- finite relabelling proofs; all numeric names retain their exact labels.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import SyntheticGeometry.Octahedral.SignedFlags using (x₀; x₁; x₂)
open import SyntheticGeometry.Octahedral.FlagCoordinates
  using (VertexLabel; EdgeLabel; TriangleLabel; corner; midpoint; facepoint;
    corner-mid; mid-face; corner-face; flag; source-label; target-label;
    first-label; last-label; long-label; coordinate-presentation;
    set-vertex-labels; coordinate-realization-equiv)
import SyntheticGeometry.Cellular.FlagPresentation as P

Vertex : Type
Vertex = VertexLabel

pattern V-v00 = corner x₀ false
pattern V-v01 = corner x₀ true
pattern V-v10 = corner x₁ false
pattern V-v11 = corner x₁ true
pattern V-v20 = corner x₂ false
pattern V-v21 = corner x₂ true
pattern V-e000 = midpoint x₀ false false
pattern V-e001 = midpoint x₀ false true
pattern V-e010 = midpoint x₀ true false
pattern V-e011 = midpoint x₀ true true
pattern V-e100 = midpoint x₁ false false
pattern V-e101 = midpoint x₁ false true
pattern V-e110 = midpoint x₁ true false
pattern V-e111 = midpoint x₁ true true
pattern V-e200 = midpoint x₂ false false
pattern V-e201 = midpoint x₂ false true
pattern V-e210 = midpoint x₂ true false
pattern V-e211 = midpoint x₂ true true
pattern V-f000 = facepoint (false , false , false)
pattern V-f100 = facepoint (true , false , false)
pattern V-f010 = facepoint (false , true , false)
pattern V-f110 = facepoint (true , true , false)
pattern V-f001 = facepoint (false , false , true)
pattern V-f101 = facepoint (true , false , true)
pattern V-f011 = facepoint (false , true , true)
pattern V-f111 = facepoint (true , true , true)

Edge : Type
Edge = EdgeLabel

pattern E-a0001 = corner-mid x₀ false false false
pattern E-a0002 = corner-mid x₀ false false true
pattern E-a0011 = corner-mid x₀ false true false
pattern E-a0012 = corner-mid x₀ false true true
pattern E-a0101 = corner-mid x₀ true false false
pattern E-a0102 = corner-mid x₀ true false true
pattern E-a0111 = corner-mid x₀ true true false
pattern E-a0112 = corner-mid x₀ true true true
pattern E-a1000 = corner-mid x₁ false false false
pattern E-a1002 = corner-mid x₁ false false true
pattern E-a1010 = corner-mid x₁ false true false
pattern E-a1012 = corner-mid x₁ false true true
pattern E-a1100 = corner-mid x₁ true false false
pattern E-a1102 = corner-mid x₁ true false true
pattern E-a1110 = corner-mid x₁ true true false
pattern E-a1112 = corner-mid x₁ true true true
pattern E-a2000 = corner-mid x₂ false false false
pattern E-a2001 = corner-mid x₂ false false true
pattern E-a2010 = corner-mid x₂ false true false
pattern E-a2011 = corner-mid x₂ false true true
pattern E-a2100 = corner-mid x₂ true false false
pattern E-a2101 = corner-mid x₂ true false true
pattern E-a2110 = corner-mid x₂ true true false
pattern E-a2111 = corner-mid x₂ true true true
pattern E-b0000 = mid-face (false , false , false) x₀
pattern E-c0000 = corner-face (false , false , false) x₀
pattern E-b0001 = mid-face (false , false , false) x₁
pattern E-c0001 = corner-face (false , false , false) x₁
pattern E-b0002 = mid-face (false , false , false) x₂
pattern E-c0002 = corner-face (false , false , false) x₂
pattern E-b1000 = mid-face (true , false , false) x₀
pattern E-c1000 = corner-face (true , false , false) x₀
pattern E-b1001 = mid-face (true , false , false) x₁
pattern E-c1001 = corner-face (true , false , false) x₁
pattern E-b1002 = mid-face (true , false , false) x₂
pattern E-c1002 = corner-face (true , false , false) x₂
pattern E-b0100 = mid-face (false , true , false) x₀
pattern E-c0100 = corner-face (false , true , false) x₀
pattern E-b0101 = mid-face (false , true , false) x₁
pattern E-c0101 = corner-face (false , true , false) x₁
pattern E-b0102 = mid-face (false , true , false) x₂
pattern E-c0102 = corner-face (false , true , false) x₂
pattern E-b1100 = mid-face (true , true , false) x₀
pattern E-c1100 = corner-face (true , true , false) x₀
pattern E-b1101 = mid-face (true , true , false) x₁
pattern E-c1101 = corner-face (true , true , false) x₁
pattern E-b1102 = mid-face (true , true , false) x₂
pattern E-c1102 = corner-face (true , true , false) x₂
pattern E-b0010 = mid-face (false , false , true) x₀
pattern E-c0010 = corner-face (false , false , true) x₀
pattern E-b0011 = mid-face (false , false , true) x₁
pattern E-c0011 = corner-face (false , false , true) x₁
pattern E-b0012 = mid-face (false , false , true) x₂
pattern E-c0012 = corner-face (false , false , true) x₂
pattern E-b1010 = mid-face (true , false , true) x₀
pattern E-c1010 = corner-face (true , false , true) x₀
pattern E-b1011 = mid-face (true , false , true) x₁
pattern E-c1011 = corner-face (true , false , true) x₁
pattern E-b1012 = mid-face (true , false , true) x₂
pattern E-c1012 = corner-face (true , false , true) x₂
pattern E-b0110 = mid-face (false , true , true) x₀
pattern E-c0110 = corner-face (false , true , true) x₀
pattern E-b0111 = mid-face (false , true , true) x₁
pattern E-c0111 = corner-face (false , true , true) x₁
pattern E-b0112 = mid-face (false , true , true) x₂
pattern E-c0112 = corner-face (false , true , true) x₂
pattern E-b1110 = mid-face (true , true , true) x₀
pattern E-c1110 = corner-face (true , true , true) x₀
pattern E-b1111 = mid-face (true , true , true) x₁
pattern E-c1111 = corner-face (true , true , true) x₁
pattern E-b1112 = mid-face (true , true , true) x₂
pattern E-c1112 = corner-face (true , true , true) x₂

Triangle : Type
Triangle = TriangleLabel

pattern T-t00001 = flag (false , false , false) x₀ false
pattern T-t00002 = flag (false , false , false) x₀ true
pattern T-t00010 = flag (false , false , false) x₁ false
pattern T-t00012 = flag (false , false , false) x₁ true
pattern T-t00020 = flag (false , false , false) x₂ false
pattern T-t00021 = flag (false , false , false) x₂ true
pattern T-t10001 = flag (true , false , false) x₀ false
pattern T-t10002 = flag (true , false , false) x₀ true
pattern T-t10010 = flag (true , false , false) x₁ false
pattern T-t10012 = flag (true , false , false) x₁ true
pattern T-t10020 = flag (true , false , false) x₂ false
pattern T-t10021 = flag (true , false , false) x₂ true
pattern T-t01001 = flag (false , true , false) x₀ false
pattern T-t01002 = flag (false , true , false) x₀ true
pattern T-t01010 = flag (false , true , false) x₁ false
pattern T-t01012 = flag (false , true , false) x₁ true
pattern T-t01020 = flag (false , true , false) x₂ false
pattern T-t01021 = flag (false , true , false) x₂ true
pattern T-t11001 = flag (true , true , false) x₀ false
pattern T-t11002 = flag (true , true , false) x₀ true
pattern T-t11010 = flag (true , true , false) x₁ false
pattern T-t11012 = flag (true , true , false) x₁ true
pattern T-t11020 = flag (true , true , false) x₂ false
pattern T-t11021 = flag (true , true , false) x₂ true
pattern T-t00101 = flag (false , false , true) x₀ false
pattern T-t00102 = flag (false , false , true) x₀ true
pattern T-t00110 = flag (false , false , true) x₁ false
pattern T-t00112 = flag (false , false , true) x₁ true
pattern T-t00120 = flag (false , false , true) x₂ false
pattern T-t00121 = flag (false , false , true) x₂ true
pattern T-t10101 = flag (true , false , true) x₀ false
pattern T-t10102 = flag (true , false , true) x₀ true
pattern T-t10110 = flag (true , false , true) x₁ false
pattern T-t10112 = flag (true , false , true) x₁ true
pattern T-t10120 = flag (true , false , true) x₂ false
pattern T-t10121 = flag (true , false , true) x₂ true
pattern T-t01101 = flag (false , true , true) x₀ false
pattern T-t01102 = flag (false , true , true) x₀ true
pattern T-t01110 = flag (false , true , true) x₁ false
pattern T-t01112 = flag (false , true , true) x₁ true
pattern T-t01120 = flag (false , true , true) x₂ false
pattern T-t01121 = flag (false , true , true) x₂ true
pattern T-t11101 = flag (true , true , true) x₀ false
pattern T-t11102 = flag (true , true , true) x₀ true
pattern T-t11110 = flag (true , true , true) x₁ false
pattern T-t11112 = flag (true , true , true) x₁ true
pattern T-t11120 = flag (true , true , true) x₂ false
pattern T-t11121 = flag (true , true , true) x₂ true

source : Edge → Vertex
source = source-label

target : Edge → Vertex
target = target-label

first : Triangle → Edge
first = first-label

last : Triangle → Edge
last = last-label

long : Triangle → Edge
long = long-label

presentation : P.Presentation ℓ-zero
presentation = coordinate-presentation

vertex-to-label : Vertex → VertexLabel
vertex-to-label x = x

label-to-vertex : VertexLabel → Vertex
label-to-vertex x = x

vertex-section : (x : VertexLabel) → vertex-to-label (label-to-vertex x) ≡ x
vertex-section x = refl

vertex-retraction : (x : Vertex) → label-to-vertex (vertex-to-label x) ≡ x
vertex-retraction x = refl

vertex-coordinate-equiv : Vertex ≃ VertexLabel
vertex-coordinate-equiv = isoToEquiv (iso vertex-to-label label-to-vertex vertex-section vertex-retraction)

edge-to-label : Edge → EdgeLabel
edge-to-label x = x

label-to-edge : EdgeLabel → Edge
label-to-edge x = x

edge-section : (x : EdgeLabel) → edge-to-label (label-to-edge x) ≡ x
edge-section x = refl

edge-retraction : (x : Edge) → label-to-edge (edge-to-label x) ≡ x
edge-retraction x = refl

edge-coordinate-equiv : Edge ≃ EdgeLabel
edge-coordinate-equiv = isoToEquiv (iso edge-to-label label-to-edge edge-section edge-retraction)

triangle-to-label : Triangle → TriangleLabel
triangle-to-label x = x

label-to-triangle : TriangleLabel → Triangle
label-to-triangle x = x

triangle-section : (x : TriangleLabel) → triangle-to-label (label-to-triangle x) ≡ x
triangle-section x = refl

triangle-retraction : (x : Triangle) → label-to-triangle (triangle-to-label x) ≡ x
triangle-retraction x = refl

triangle-coordinate-equiv : Triangle ≃ TriangleLabel
triangle-coordinate-equiv = isoToEquiv (iso triangle-to-label label-to-triangle triangle-section triangle-retraction)

numeric-relabelling : P.Relabelling presentation coordinate-presentation
P.Relabelling.vertices numeric-relabelling = vertex-coordinate-equiv
P.Relabelling.edges numeric-relabelling = edge-coordinate-equiv
P.Relabelling.triangles numeric-relabelling = triangle-coordinate-equiv
P.Relabelling.source-natural numeric-relabelling e = refl
P.Relabelling.target-natural numeric-relabelling e = refl
P.Relabelling.first-natural numeric-relabelling t = refl
P.Relabelling.last-natural numeric-relabelling t = refl
P.Relabelling.long-natural numeric-relabelling t = refl

set-vertices : isSet Vertex
set-vertices = isOfHLevelRespectEquiv 2 (invEquiv vertex-coordinate-equiv) set-vertex-labels

numeric-presentation-path : presentation ≡ coordinate-presentation
numeric-presentation-path = P.presentation-path numeric-relabelling set-vertices

NumericCone : Type
NumericCone = P.Realization presentation

numeric-cone-coordinates : NumericCone ≃ P.Realization coordinate-presentation
numeric-cone-coordinates = P.relabel-realization numeric-relabelling set-vertices

numeric-cone-signed : NumericCone ≃ SyntheticGeometry.Octahedral.FlagCoordinates.Standard.ConeRealization
numeric-cone-signed = compEquiv numeric-cone-coordinates coordinate-realization-equiv

numeric-chamber-beta : (t : Triangle)
  → transport (cong P.Presentation.Triangle numeric-presentation-path) t ≡ triangle-to-label t
numeric-chamber-beta = P.relabel-triangle-beta numeric-relabelling set-vertices
