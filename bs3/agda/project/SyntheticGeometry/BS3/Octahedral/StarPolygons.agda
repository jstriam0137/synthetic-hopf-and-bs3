{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.StarPolygons where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R

private
  return-edge : {A : Type} {x y z : A} (p : x ≡ y) (q : z ≡ y)
    → (p ∙ sym q) ∙ q ≡ refl ∙ p
  return-edge p q = sym (assoc p (sym q) q)
    ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p) ∙ lUnit p

module Four where
  data Node : Type where
    n0 n1 n2 n3 : Node
  data Arc : Type where
    b0 b1 b2 b3 : Arc

  source target : Arc → Node
  source b0 = n1
  source b1 = n1
  source b2 = n3
  source b3 = n3
  target b0 = n0
  target b1 = n2
  target b2 = n2
  target b3 = n0

  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Arc
  R.source diagram = source
  R.target diagram = target
  Polygon : Type
  Polygon = R.Realization diagram

  collapse : Polygon → C.S¹
  collapse (G.vertex _) = C.base
  collapse (G.edge b0 j) = C.base
  collapse (G.edge b1 j) = C.base
  collapse (G.edge b2 j) = C.base
  collapse (G.edge b3 j) = C.loop j

  tree0 : Path Polygon (G.vertex n0) (G.vertex n0)
  tree0 = refl
  tree1 : Path Polygon (G.vertex n0) (G.vertex n1)
  tree1 = tree0 ∙ sym (G.edge b0)
  tree2 : Path Polygon (G.vertex n0) (G.vertex n2)
  tree2 = tree1 ∙ G.edge b1
  tree3 : Path Polygon (G.vertex n0) (G.vertex n3)
  tree3 = tree2 ∙ sym (G.edge b2)

  tree : (v : Node) → Path Polygon (G.vertex n0) (G.vertex v)
  tree n0 = tree0
  tree n1 = tree1
  tree n2 = tree2
  tree n3 = tree3

  perimeter : Path Polygon (G.vertex n0) (G.vertex n0)
  perimeter = tree n3 ∙ G.edge b3
  around : C.S¹ → Polygon
  around C.base = G.vertex n0
  around (C.loop i) = perimeter i

  around-collapse : (x : Polygon) → around (collapse x) ≡ x
  around-collapse (G.vertex v) = tree v
  around-collapse (G.edge b0 i) j = compPath→Square
    {p = tree n1} {q = tree n0} {r = refl} {s = G.edge b0} (return-edge (tree n0) (G.edge b0)) j i
  around-collapse (G.edge b1 i) j = compPath→Square
    {p = tree n1} {q = tree n2} {r = refl} {s = G.edge b1} (lUnit (tree n2)) j i
  around-collapse (G.edge b2 i) j = compPath→Square
    {p = tree n3} {q = tree n2} {r = refl} {s = G.edge b2} (return-edge (tree n2) (G.edge b2)) j i
  around-collapse (G.edge b3 i) j = compPath→Square
    {p = tree n3} {q = tree n0} {r = perimeter} {s = G.edge b3} (rUnit perimeter) j i

  collapse-tree0 : cong collapse tree0 ≡ refl
  collapse-tree0 = refl
  collapse-tree1 : cong collapse tree1 ≡ refl
  collapse-tree1 = cong-∙ collapse tree0 (sym (G.edge b0))
    ∙ cong (_∙ refl) collapse-tree0 ∙ sym (rUnit refl)
  collapse-tree2 : cong collapse tree2 ≡ refl
  collapse-tree2 = cong-∙ collapse tree1 (G.edge b1)
    ∙ cong (_∙ refl) collapse-tree1 ∙ sym (rUnit refl)
  collapse-tree3 : cong collapse tree3 ≡ refl
  collapse-tree3 = cong-∙ collapse tree2 (sym (G.edge b2))
    ∙ cong (_∙ refl) collapse-tree2 ∙ sym (rUnit refl)

  collapse-tree : (v : Node) → cong collapse (tree v) ≡ refl
  collapse-tree n0 = collapse-tree0
  collapse-tree n1 = collapse-tree1
  collapse-tree n2 = collapse-tree2
  collapse-tree n3 = collapse-tree3

  collapse-perimeter : cong collapse perimeter ≡ C.loop
  collapse-perimeter = cong-∙ collapse (tree n3) (G.edge b3)
    ∙ cong (_∙ C.loop) (collapse-tree n3) ∙ sym (lUnit C.loop)
  collapse-around : (x : C.S¹) → collapse (around x) ≡ x
  collapse-around C.base = refl
  collapse-around (C.loop i) j = collapse-perimeter j i

  abstract
    circle : Polygon ≃ C.S¹
    circle = isoToEquiv (iso collapse around collapse-around around-collapse)

module Six where
  data Node : Type where
    n0 n1 n2 n3 n4 n5 : Node
  data Arc : Type where
    b0 b1 b2 b3 b4 b5 : Arc

  source target : Arc → Node
  source b0 = n1
  source b1 = n1
  source b2 = n3
  source b3 = n3
  source b4 = n5
  source b5 = n5
  target b0 = n0
  target b1 = n2
  target b2 = n2
  target b3 = n4
  target b4 = n4
  target b5 = n0

  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Arc
  R.source diagram = source
  R.target diagram = target
  Polygon : Type
  Polygon = R.Realization diagram

  collapse : Polygon → C.S¹
  collapse (G.vertex _) = C.base
  collapse (G.edge b0 j) = C.base
  collapse (G.edge b1 j) = C.base
  collapse (G.edge b2 j) = C.base
  collapse (G.edge b3 j) = C.base
  collapse (G.edge b4 j) = C.base
  collapse (G.edge b5 j) = C.loop j

  tree0 : Path Polygon (G.vertex n0) (G.vertex n0)
  tree0 = refl
  tree1 : Path Polygon (G.vertex n0) (G.vertex n1)
  tree1 = tree0 ∙ sym (G.edge b0)
  tree2 : Path Polygon (G.vertex n0) (G.vertex n2)
  tree2 = tree1 ∙ G.edge b1
  tree3 : Path Polygon (G.vertex n0) (G.vertex n3)
  tree3 = tree2 ∙ sym (G.edge b2)
  tree4 : Path Polygon (G.vertex n0) (G.vertex n4)
  tree4 = tree3 ∙ G.edge b3
  tree5 : Path Polygon (G.vertex n0) (G.vertex n5)
  tree5 = tree4 ∙ sym (G.edge b4)

  tree : (v : Node) → Path Polygon (G.vertex n0) (G.vertex v)
  tree n0 = tree0
  tree n1 = tree1
  tree n2 = tree2
  tree n3 = tree3
  tree n4 = tree4
  tree n5 = tree5

  perimeter : Path Polygon (G.vertex n0) (G.vertex n0)
  perimeter = tree n5 ∙ G.edge b5
  around : C.S¹ → Polygon
  around C.base = G.vertex n0
  around (C.loop i) = perimeter i

  around-collapse : (x : Polygon) → around (collapse x) ≡ x
  around-collapse (G.vertex v) = tree v
  around-collapse (G.edge b0 i) j = compPath→Square
    {p = tree n1} {q = tree n0} {r = refl} {s = G.edge b0} (return-edge (tree n0) (G.edge b0)) j i
  around-collapse (G.edge b1 i) j = compPath→Square
    {p = tree n1} {q = tree n2} {r = refl} {s = G.edge b1} (lUnit (tree n2)) j i
  around-collapse (G.edge b2 i) j = compPath→Square
    {p = tree n3} {q = tree n2} {r = refl} {s = G.edge b2} (return-edge (tree n2) (G.edge b2)) j i
  around-collapse (G.edge b3 i) j = compPath→Square
    {p = tree n3} {q = tree n4} {r = refl} {s = G.edge b3} (lUnit (tree n4)) j i
  around-collapse (G.edge b4 i) j = compPath→Square
    {p = tree n5} {q = tree n4} {r = refl} {s = G.edge b4} (return-edge (tree n4) (G.edge b4)) j i
  around-collapse (G.edge b5 i) j = compPath→Square
    {p = tree n5} {q = tree n0} {r = perimeter} {s = G.edge b5} (rUnit perimeter) j i

  collapse-tree0 : cong collapse tree0 ≡ refl
  collapse-tree0 = refl
  collapse-tree1 : cong collapse tree1 ≡ refl
  collapse-tree1 = cong-∙ collapse tree0 (sym (G.edge b0))
    ∙ cong (_∙ refl) collapse-tree0 ∙ sym (rUnit refl)
  collapse-tree2 : cong collapse tree2 ≡ refl
  collapse-tree2 = cong-∙ collapse tree1 (G.edge b1)
    ∙ cong (_∙ refl) collapse-tree1 ∙ sym (rUnit refl)
  collapse-tree3 : cong collapse tree3 ≡ refl
  collapse-tree3 = cong-∙ collapse tree2 (sym (G.edge b2))
    ∙ cong (_∙ refl) collapse-tree2 ∙ sym (rUnit refl)
  collapse-tree4 : cong collapse tree4 ≡ refl
  collapse-tree4 = cong-∙ collapse tree3 (G.edge b3)
    ∙ cong (_∙ refl) collapse-tree3 ∙ sym (rUnit refl)
  collapse-tree5 : cong collapse tree5 ≡ refl
  collapse-tree5 = cong-∙ collapse tree4 (sym (G.edge b4))
    ∙ cong (_∙ refl) collapse-tree4 ∙ sym (rUnit refl)

  collapse-tree : (v : Node) → cong collapse (tree v) ≡ refl
  collapse-tree n0 = collapse-tree0
  collapse-tree n1 = collapse-tree1
  collapse-tree n2 = collapse-tree2
  collapse-tree n3 = collapse-tree3
  collapse-tree n4 = collapse-tree4
  collapse-tree n5 = collapse-tree5

  collapse-perimeter : cong collapse perimeter ≡ C.loop
  collapse-perimeter = cong-∙ collapse (tree n5) (G.edge b5)
    ∙ cong (_∙ C.loop) (collapse-tree n5) ∙ sym (lUnit C.loop)
  collapse-around : (x : C.S¹) → collapse (around x) ≡ x
  collapse-around C.base = refl
  collapse-around (C.loop i) j = collapse-perimeter j i

  abstract
    circle : Polygon ≃ C.S¹
    circle = isoToEquiv (iso collapse around collapse-around around-collapse)

module Eight where
  data Node : Type where
    n0 n1 n2 n3 n4 n5 n6 n7 : Node
  data Arc : Type where
    b0 b1 b2 b3 b4 b5 b6 b7 : Arc

  source target : Arc → Node
  source b0 = n1
  source b1 = n1
  source b2 = n3
  source b3 = n3
  source b4 = n5
  source b5 = n5
  source b6 = n7
  source b7 = n7
  target b0 = n0
  target b1 = n2
  target b2 = n2
  target b3 = n4
  target b4 = n4
  target b5 = n6
  target b6 = n6
  target b7 = n0

  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Arc
  R.source diagram = source
  R.target diagram = target
  Polygon : Type
  Polygon = R.Realization diagram

  collapse : Polygon → C.S¹
  collapse (G.vertex _) = C.base
  collapse (G.edge b0 j) = C.base
  collapse (G.edge b1 j) = C.base
  collapse (G.edge b2 j) = C.base
  collapse (G.edge b3 j) = C.base
  collapse (G.edge b4 j) = C.base
  collapse (G.edge b5 j) = C.base
  collapse (G.edge b6 j) = C.base
  collapse (G.edge b7 j) = C.loop j

  tree0 : Path Polygon (G.vertex n0) (G.vertex n0)
  tree0 = refl
  tree1 : Path Polygon (G.vertex n0) (G.vertex n1)
  tree1 = tree0 ∙ sym (G.edge b0)
  tree2 : Path Polygon (G.vertex n0) (G.vertex n2)
  tree2 = tree1 ∙ G.edge b1
  tree3 : Path Polygon (G.vertex n0) (G.vertex n3)
  tree3 = tree2 ∙ sym (G.edge b2)
  tree4 : Path Polygon (G.vertex n0) (G.vertex n4)
  tree4 = tree3 ∙ G.edge b3
  tree5 : Path Polygon (G.vertex n0) (G.vertex n5)
  tree5 = tree4 ∙ sym (G.edge b4)
  tree6 : Path Polygon (G.vertex n0) (G.vertex n6)
  tree6 = tree5 ∙ G.edge b5
  tree7 : Path Polygon (G.vertex n0) (G.vertex n7)
  tree7 = tree6 ∙ sym (G.edge b6)

  tree : (v : Node) → Path Polygon (G.vertex n0) (G.vertex v)
  tree n0 = tree0
  tree n1 = tree1
  tree n2 = tree2
  tree n3 = tree3
  tree n4 = tree4
  tree n5 = tree5
  tree n6 = tree6
  tree n7 = tree7

  perimeter : Path Polygon (G.vertex n0) (G.vertex n0)
  perimeter = tree n7 ∙ G.edge b7
  around : C.S¹ → Polygon
  around C.base = G.vertex n0
  around (C.loop i) = perimeter i

  around-collapse : (x : Polygon) → around (collapse x) ≡ x
  around-collapse (G.vertex v) = tree v
  around-collapse (G.edge b0 i) j = compPath→Square
    {p = tree n1} {q = tree n0} {r = refl} {s = G.edge b0} (return-edge (tree n0) (G.edge b0)) j i
  around-collapse (G.edge b1 i) j = compPath→Square
    {p = tree n1} {q = tree n2} {r = refl} {s = G.edge b1} (lUnit (tree n2)) j i
  around-collapse (G.edge b2 i) j = compPath→Square
    {p = tree n3} {q = tree n2} {r = refl} {s = G.edge b2} (return-edge (tree n2) (G.edge b2)) j i
  around-collapse (G.edge b3 i) j = compPath→Square
    {p = tree n3} {q = tree n4} {r = refl} {s = G.edge b3} (lUnit (tree n4)) j i
  around-collapse (G.edge b4 i) j = compPath→Square
    {p = tree n5} {q = tree n4} {r = refl} {s = G.edge b4} (return-edge (tree n4) (G.edge b4)) j i
  around-collapse (G.edge b5 i) j = compPath→Square
    {p = tree n5} {q = tree n6} {r = refl} {s = G.edge b5} (lUnit (tree n6)) j i
  around-collapse (G.edge b6 i) j = compPath→Square
    {p = tree n7} {q = tree n6} {r = refl} {s = G.edge b6} (return-edge (tree n6) (G.edge b6)) j i
  around-collapse (G.edge b7 i) j = compPath→Square
    {p = tree n7} {q = tree n0} {r = perimeter} {s = G.edge b7} (rUnit perimeter) j i

  collapse-tree0 : cong collapse tree0 ≡ refl
  collapse-tree0 = refl
  collapse-tree1 : cong collapse tree1 ≡ refl
  collapse-tree1 = cong-∙ collapse tree0 (sym (G.edge b0))
    ∙ cong (_∙ refl) collapse-tree0 ∙ sym (rUnit refl)
  collapse-tree2 : cong collapse tree2 ≡ refl
  collapse-tree2 = cong-∙ collapse tree1 (G.edge b1)
    ∙ cong (_∙ refl) collapse-tree1 ∙ sym (rUnit refl)
  collapse-tree3 : cong collapse tree3 ≡ refl
  collapse-tree3 = cong-∙ collapse tree2 (sym (G.edge b2))
    ∙ cong (_∙ refl) collapse-tree2 ∙ sym (rUnit refl)
  collapse-tree4 : cong collapse tree4 ≡ refl
  collapse-tree4 = cong-∙ collapse tree3 (G.edge b3)
    ∙ cong (_∙ refl) collapse-tree3 ∙ sym (rUnit refl)
  collapse-tree5 : cong collapse tree5 ≡ refl
  collapse-tree5 = cong-∙ collapse tree4 (sym (G.edge b4))
    ∙ cong (_∙ refl) collapse-tree4 ∙ sym (rUnit refl)
  collapse-tree6 : cong collapse tree6 ≡ refl
  collapse-tree6 = cong-∙ collapse tree5 (G.edge b5)
    ∙ cong (_∙ refl) collapse-tree5 ∙ sym (rUnit refl)
  collapse-tree7 : cong collapse tree7 ≡ refl
  collapse-tree7 = cong-∙ collapse tree6 (sym (G.edge b6))
    ∙ cong (_∙ refl) collapse-tree6 ∙ sym (rUnit refl)

  collapse-tree : (v : Node) → cong collapse (tree v) ≡ refl
  collapse-tree n0 = collapse-tree0
  collapse-tree n1 = collapse-tree1
  collapse-tree n2 = collapse-tree2
  collapse-tree n3 = collapse-tree3
  collapse-tree n4 = collapse-tree4
  collapse-tree n5 = collapse-tree5
  collapse-tree n6 = collapse-tree6
  collapse-tree n7 = collapse-tree7

  collapse-perimeter : cong collapse perimeter ≡ C.loop
  collapse-perimeter = cong-∙ collapse (tree n7) (G.edge b7)
    ∙ cong (_∙ C.loop) (collapse-tree n7) ∙ sym (lUnit C.loop)
  collapse-around : (x : C.S¹) → collapse (around x) ≡ x
  collapse-around C.base = refl
  collapse-around (C.loop i) j = collapse-perimeter j i

  abstract
    circle : Polygon ≃ C.S¹
    circle = isoToEquiv (iso collapse around collapse-around around-collapse)
