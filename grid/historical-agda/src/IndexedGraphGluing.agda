{-# OPTIONS --cubical --safe #-}

-- Gluing relative indexed graphs with different sets of new vertices.
-- The common part C is an arbitrary TYPE, so it retains all its paths
-- and higher cells. Nothing enumerates its vertices or truncates C.
-- This complements, but does not yet prove, arbitrary 2D-cover gluing.
module IndexedGraphGluing where

open import Agda.Primitive.Cubical
  using (I; i0; i1)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;
            primHComp to hcomp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import IndexedCellularGluing
  using (Pushout; inl; inr; push; TwoSidedEquivalence;
         forward; backward; section; retraction; cong)

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B
infixr 10 _⊎_

-- A whole square changing both endpoints of an edge. Its top side is
-- the original q; the bottom is the chosen corrected edge. No function
-- is assumed to preserve hcomp: the inverse below maps THIS square.
adjust-edge : {X : Set} {x₀ x₁ y₀ y₁ : X}
  (p₀ : x₀ ≡ y₀) (p₁ : x₁ ≡ y₁) (q : y₀ ≡ y₁) →
  (i j : I) → X
adjust-edge p₀ p₁ q i j =
  hcomp (λ k → λ { (i = i0) → p₀ (j ∨ (~ k))
                 ; (i = i1) → p₁ (j ∨ (~ k))
                 ; (j = i1) → q i }) (q i)

module GraphCover (C VL VR : Set)
  (EL : (C ⊎ VL) → (C ⊎ VL) → Set)
  (ER : (C ⊎ VR) → (C ⊎ VR) → Set) where

  Node : Set
  Node = C ⊎ (VL ⊎ VR)

  node-left : C ⊎ VL → Node
  node-left (left c) = left c
  node-left (right l) = right (left l)

  node-right : C ⊎ VR → Node
  node-right (left c) = left c
  node-right (right r) = right (right r)

  data LeftGraph : Set where
    lp : C ⊎ VL → LeftGraph
    le : {x y : C ⊎ VL} → EL x y → lp x ≡ lp y

  data RightGraph : Set where
    rp : C ⊎ VR → RightGraph
    re : {x y : C ⊎ VR} → ER x y → rp x ≡ rp y

  data WholeGraph : Set where
    wp : Node → WholeGraph
    wl : {x y : C ⊎ VL} → EL x y → wp (node-left x) ≡ wp (node-left y)
    wr : {x y : C ⊎ VR} → ER x y → wp (node-right x) ≡ wp (node-right y)

  common-left : C → LeftGraph
  common-left c = lp (left c)
  common-right : C → RightGraph
  common-right c = rp (left c)

  GluedGraph : Set
  GluedGraph = Pushout common-left common-right

  include-left : LeftGraph → WholeGraph
  include-left (lp x) = wp (node-left x)
  include-left (le e i) = wl e i
  include-right : RightGraph → WholeGraph
  include-right (rp x) = wp (node-right x)
  include-right (re e i) = wr e i

  merge : GluedGraph → WholeGraph
  merge (inl l) = include-left l
  merge (inr r) = include-right r
  merge (push c i) = wp (left c)

  split-node : Node → GluedGraph
  split-node (left c) = inl (lp (left c))
  split-node (right (left l)) = inl (lp (right l))
  split-node (right (right r)) = inr (rp (right r))

  right-bridge : (x : C ⊎ VR) → split-node (node-right x) ≡ inr (rp x)
  right-bridge (left c) i = push c i
  right-bridge (right r) i = inr (rp (right r))

  split-left-edge : {x y : C ⊎ VL} → (e : EL x y) →
    split-node (node-left x) ≡ split-node (node-left y)
  split-left-edge {left c} {left d} e i = inl (le e i)
  split-left-edge {left c} {right l} e i = inl (le e i)
  split-left-edge {right l} {left c} e i = inl (le e i)
  split-left-edge {right l} {right m} e i = inl (le e i)

  right-edge-square : {x y : C ⊎ VR} → (e : ER x y) →
    (i j : I) → GluedGraph
  right-edge-square {x} {y} e =
    adjust-edge (right-bridge x) (right-bridge y) (cong inr (re e))

  split : WholeGraph → GluedGraph
  split (wp x) = split-node x
  split (wl e i) = split-left-edge e i
  split (wr e i) = right-edge-square e i i0

  whole-section : (w : WholeGraph) → merge (split w) ≡ w
  whole-section (wp (left c)) j = wp (left c)
  whole-section (wp (right (left l))) j = wp (right (left l))
  whole-section (wp (right (right r))) j = wp (right (right r))
  whole-section (wl {left c} {left d} e i) j = wl e i
  whole-section (wl {left c} {right l} e i) j = wl e i
  whole-section (wl {right l} {left c} e i) j = wl e i
  whole-section (wl {right l} {right m} e i) j = wl e i
  whole-section (wr {left c} {left d} e i) j = merge (right-edge-square e i j)
  whole-section (wr {left c} {right r} e i) j = merge (right-edge-square e i j)
  whole-section (wr {right r} {left c} e i) j = merge (right-edge-square e i j)
  whole-section (wr {right r} {right s} e i) j = merge (right-edge-square e i j)

  left-return : (l : LeftGraph) → split (include-left l) ≡ inl l
  left-return (lp (left c)) j = inl (lp (left c))
  left-return (lp (right l)) j = inl (lp (right l))
  left-return (le {left c} {left d} e i) j = inl (le e i)
  left-return (le {left c} {right l} e i) j = inl (le e i)
  left-return (le {right l} {left c} e i) j = inl (le e i)
  left-return (le {right l} {right m} e i) j = inl (le e i)

  right-return : (r : RightGraph) → split (include-right r) ≡ inr r
  right-return (rp x) j = right-bridge x j
  right-return (re e i) j = right-edge-square e i j

  glued-retraction : (g : GluedGraph) → split (merge g) ≡ g
  glued-retraction (inl l) j = left-return l j
  glued-retraction (inr r) j = right-return r j
  glued-retraction (push c i) j = push c (i ∧ j)

  graph-cover-gluing : TwoSidedEquivalence GluedGraph WholeGraph
  forward graph-cover-gluing = merge
  backward graph-cover-gluing = split
  section graph-cover-gluing = whole-section
  retraction graph-cover-gluing = glued-retraction

  -- The entire overlap is quantified over C, not just over graph vertices.
  overlap-restriction : (c : C) (i j : I) →
    glued-retraction (push c i) j ≡ push c (i ∧ j)
  overlap-restriction c i j k = push c (i ∧ j)

  -- Both endpoint corrections and the original selected edge remain in
  -- the inverse's square. This applies also to edges touching the overlap.
  right-edge-restriction : {x y : C ⊎ VR} (e : ER x y) →
    PathP (λ j → right-bridge x j ≡ right-bridge y j)
      (λ i → split (include-right (re e i))) (cong inr (re e))
  right-edge-restriction e j i = right-edge-square e i j
