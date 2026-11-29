{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.TriangleCircle where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphSubdivision as Sub

data Three : Type where
  z o t : Three
next : Three → Three
next z = o
next o = t
next t = z

diagram : R.Diagram ℓ-zero
R.Vertices diagram = Three
R.Edges diagram = Three
R.source diagram x = x
R.target diagram = next
Triangle : Type
Triangle = R.Realization diagram

collapse : Triangle → C.S¹
collapse (G.vertex _) = C.base
collapse (G.edge z i) = C.base
collapse (G.edge o i) = C.base
collapse (G.edge t i) = C.loop i

tree : (v : Three) → Path Triangle (G.vertex z) (G.vertex v)
tree z = refl
tree o = refl ∙ G.edge z
tree t = (refl ∙ G.edge z) ∙ G.edge o
perimeter : Path Triangle (G.vertex z) (G.vertex z)
perimeter = tree t ∙ G.edge t
around : C.S¹ → Triangle
around C.base = G.vertex z
around (C.loop i) = perimeter i

around-collapse : (x : Triangle) → around (collapse x) ≡ x
around-collapse (G.vertex v) = tree v
around-collapse (G.edge z i) j = compPath-filler refl (G.edge z) i j
around-collapse (G.edge o i) j = compPath-filler (tree o) (G.edge o) i j
around-collapse (G.edge t i) j = compPath→Square
  {p = tree t} {q = refl} {r = perimeter} {s = G.edge t} (rUnit perimeter) j i

collapse-tree : (v : Three) → cong collapse (tree v) ≡ refl
collapse-tree z = refl
collapse-tree o = cong-∙ collapse refl (G.edge z) ∙ sym (rUnit refl)
collapse-tree t = cong-∙ collapse (tree o) (G.edge o)
  ∙ cong (_∙ refl) (collapse-tree o) ∙ sym (rUnit refl)
collapse-perimeter : cong collapse perimeter ≡ C.loop
collapse-perimeter = cong-∙ collapse (tree t) (G.edge t)
  ∙ cong (_∙ C.loop) (collapse-tree t) ∙ sym (lUnit C.loop)
collapse-around : (x : C.S¹) → collapse (around x) ≡ x
collapse-around C.base = refl
collapse-around (C.loop i) j = collapse-perimeter j i

abstract
  circle : Triangle ≃ C.S¹
  circle = isoToEquiv (iso collapse around collapse-around around-collapse)

module Hexagon = Sub.Subdivision diagram
module Dodecagon = Sub.Subdivision Hexagon.diagram
hexagon-circle : Hexagon.Graph ≃ C.S¹
hexagon-circle = compEquiv Hexagon.equivalence circle
dodecagon-circle : Dodecagon.Graph ≃ C.S¹
dodecagon-circle = compEquiv Dodecagon.equivalence hexagon-circle
