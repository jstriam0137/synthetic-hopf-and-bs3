{-# OPTIONS --cubical --safe #-}

-- Compact indexed cellular gluing, using only Agda builtins and the
-- checked Disk2/Boundary2 presentation supplied with the manuscript.
--
-- Scope: arbitrary indexed square families attached to ONE shared graph.
-- The graph itself may have arbitrarily many indexed vertices and edges.
-- This is not yet gluing for arbitrary face-closed covers with different
-- 1-skeleta, nor a seven-dimensional realization theorem.
module IndexedCellularGluing where

open import Agda.Primitive.Cubical
  using (I; i0; i1)
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;
            primHComp to hcomp)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import FiniteCubicalExamples
  using (Disk2; Boundary2; inc;
         b00; b01; b10; b11; b0x; b1x; bx0; bx1)

private
  variable
    X Y : Set
    x y z : X

refl : x ≡ x
refl {x = x} i = x

sym : x ≡ y → y ≡ x
sym p i = p (~ i)

cong : (f : X → Y) → x ≡ y → f x ≡ f y
cong f p i = f (p i)

infixr 30 _∙_
_∙_ : x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i =
  hcomp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

-- The entire composition square; the upper-right endpoint moves along q.
comp-fill : (p : x ≡ y) (q : y ≡ z) →
  PathP (λ j → x ≡ q j) p (p ∙ q)
comp-fill {x = x} p q j i =
  hcomp (λ k → λ { (i = i0) → x
                 ; (i = i1) → q (j ∧ k)
                 ; (j = i0) → p i }) (p i)

-- The other composition square, with moving left endpoint.
comp-fill-left : (p : x ≡ y) (q : y ≡ z) →
  PathP (λ j → p (~ j) ≡ z) q (p ∙ q)
comp-fill-left p q j i =
  hcomp (λ k → λ { (i = i0) → p (~ j)
                 ; (i = i1) → q k
                 ; (j = i0) → q (i ∧ k) })
        (p (i ∨ (~ j)))

left-unit : (p : x ≡ y) → p ≡ refl ∙ p
left-unit {x = x} p j i =
  hcomp (λ k → λ { (i = i0) → x
                 ; (i = i1) → p ((~ j) ∨ k)
                 ; (j = i0) → p i })
        (p ((~ j) ∧ i))

-- An ordinary function does not preserve hcomp definitionally. This
-- explicit cube is used below instead of assuming such preservation.
cong-compose : (f : X → Y) (p : x ≡ y) (q : y ≡ z) →
  cong f (p ∙ q) ≡ cong f p ∙ cong f q
cong-compose {x = x} f p q j i =
  hcomp (λ k → λ { (j = i0) → f (comp-fill p q k i)
                 ; (j = i1) → comp-fill (cong f p) (cong f q) k i
                 ; (i = i0) → f x
                 ; (i = i1) → f (q k) })
        (f (p i))

record TwoSidedEquivalence (A B : Set) : Set where
  field
    forward : A → B
    backward : B → A
    section : (b : B) → forward (backward b) ≡ b
    retraction : (a : A) → backward (forward a) ≡ a
open TwoSidedEquivalence public

data Pushout {A B C : Set} (f : A → B) (g : A → C) : Set where
  inl : B → Pushout f g
  inr : C → Pushout f g
  push : (a : A) → inl (f a) ≡ inr (g a)

-- Indexed attachment along a WHOLE boundary map. Parameters C and D
-- remain arbitrary here; the concrete 2D maps are constructed below.
data Attach {A C D : Set} (ι : C → D)
  (S : Set) (α : S → C → A) : Set where
  base : A → Attach ι S α
  cell : S → D → Attach ι S α
  attach : (s : S) (b : C) → base (α s b) ≡ cell s (ι b)

-- The union has ONE copy of the shared base and both families of cells.
-- It is defined independently of the pushout of the two Attach types.
data Union {A C D : Set} (ι : C → D)
  (SL SR : Set) (α : SL → C → A) (β : SR → C → A) : Set where
  core : A → Union ι SL SR α β
  left-cell : SL → D → Union ι SL SR α β
  right-cell : SR → D → Union ι SL SR α β
  left-attach : (s : SL) (b : C) → core (α s b) ≡ left-cell s (ι b)
  right-attach : (s : SR) (b : C) → core (β s b) ≡ right-cell s (ι b)

module AttachmentGluing {A C D : Set} (ι : C → D)
  (SL SR : Set) (α : SL → C → A) (β : SR → C → A) where

  Left : Set
  Left = Attach ι SL α
  Right : Set
  Right = Attach ι SR β
  left-base : A → Left
  left-base = base
  right-base : A → Right
  right-base = base
  Glued : Set
  Glued = Pushout left-base right-base
  Joined : Set
  Joined = Union ι SL SR α β

  left-include : Left → Joined
  left-include (base a) = core a
  left-include (cell s x) = left-cell s x
  left-include (attach s b i) = left-attach s b i

  right-include : Right → Joined
  right-include (base a) = core a
  right-include (cell s x) = right-cell s x
  right-include (attach s b i) = right-attach s b i

  glue-forward : Glued → Joined
  glue-forward (inl x) = left-include x
  glue-forward (inr x) = right-include x
  glue-forward (push a i) = core a

  glue-backward : Joined → Glued
  glue-backward (core a) = inl (base a)
  glue-backward (left-cell s x) = inl (cell s x)
  glue-backward (right-cell s x) = inr (cell s x)
  glue-backward (left-attach s b i) = inl (attach s b i)
  glue-backward (right-attach s b i) =
    (push (β s b) ∙ cong inr (attach s b)) i

  -- The first inverse homotopy preserves each entire attaching boundary.
  -- The right attachment uses actual functoriality of composition and
  -- its unit cube; no hcomp preservation by glue-forward is assumed.
  union-section : (u : Joined) → glue-forward (glue-backward u) ≡ u
  union-section (core a) j = core a
  union-section (left-cell s x) j = left-cell s x
  union-section (right-cell s x) j = right-cell s x
  union-section (left-attach s b i) j = left-attach s b i
  union-section (right-attach s b i) j =
    (cong-compose glue-forward (push (β s b)) (cong inr (attach s b))
      ∙ sym (left-unit (right-attach s b))) j i

  left-return : (x : Left) → glue-backward (left-include x) ≡ inl x
  left-return (base a) j = inl (base a)
  left-return (cell s x) j = inl (cell s x)
  left-return (attach s b i) j = inl (attach s b i)

  right-return : (x : Right) → glue-backward (right-include x) ≡ inr x
  right-return (base a) j = push a j
  right-return (cell s x) j = inr (cell s x)
  right-return (attach s b i) j =
    comp-fill-left (push (β s b)) (cong inr (attach s b)) (~ j) i

  -- Whole higher overlap, not merely a comparison at selected vertices.
  -- A is arbitrary, so all its paths and higher cells are retained.
  overlap-return : (a : A) →
    PathP (λ i → glue-backward (glue-forward (push a i)) ≡ push a i)
      (left-return (base a)) (right-return (base a))
  overlap-return a i j = push a (i ∧ j)

  pushout-retraction : (p : Glued) → glue-backward (glue-forward p) ≡ p
  pushout-retraction (inl x) j = left-return x j
  pushout-retraction (inr x) j = right-return x j
  pushout-retraction (push a i) j = overlap-return a i j

  attachment-gluing : TwoSidedEquivalence Glued Joined
  forward attachment-gluing = glue-forward
  backward attachment-gluing = glue-backward
  section attachment-gluing = union-section
  retraction attachment-gluing = pushout-retraction

  -- These restrictions quantify over ALL boundary points. In the 2D
  -- specialization, b includes the four path constructors of Boundary2.
  right-attachment-return : (s : SR) (b : C) →
    PathP (λ j → push (β s b) j ≡ inr (cell s (ι b)))
      (λ i → glue-backward (right-include (attach s b i)))
      (cong inr (attach s b))
  right-attachment-return s b j i = right-return (attach s b i) j

  overlap-whole-restriction : (a : A) (i j : I) →
    pushout-retraction (push a i) j ≡ push a (i ∧ j)
  overlap-whole-restriction a i j k = push a (i ∧ j)

-- An indexed 1-skeleton: no enumeration of its vertices or edges.
data Graph (V : Set) (E : V → V → Set) : Set where
  vertex : V → Graph V E
  edge : {v w : V} → E v w → vertex v ≡ vertex w

-- Typed incidences make each endpoint explicit. No equality of vertex
-- indices, or equality of selected graph paths, is silently discarded.
record SquareBoundary (V : Set) (E : V → V → Set) : Set where
  field
    v00 v01 v10 v11 : V
    e0x : E v00 v01
    e1x : E v10 v11
    ex0 : E v00 v10
    ex1 : E v01 v11
open SquareBoundary public

boundary-map : {V : Set} {E : V → V → Set} →
  SquareBoundary V E → Boundary2 → Graph V E
boundary-map s b00 = vertex (v00 s)
boundary-map s b01 = vertex (v01 s)
boundary-map s b10 = vertex (v10 s)
boundary-map s b11 = vertex (v11 s)
boundary-map s (b0x i) = edge (e0x s) i
boundary-map s (b1x i) = edge (e1x s) i
boundary-map s (bx0 i) = edge (ex0 s) i
boundary-map s (bx1 i) = edge (ex1 s) i

module Indexed2DGluing (V : Set) (E : V → V → Set)
  (SL SR : Set) (left-boundary : SL → SquareBoundary V E)
  (right-boundary : SR → SquareBoundary V E) where

  -- Actual attaching maps, including every path-constructor computation.
  left-attaching : SL → Boundary2 → Graph V E
  left-attaching s = boundary-map (left-boundary s)

  right-attaching : SR → Boundary2 → Graph V E
  right-attaching s = boundary-map (right-boundary s)

  module G = AttachmentGluing inc SL SR left-attaching right-attaching
  open G public

  indexed-cellular-gluing : TwoSidedEquivalence Glued Joined
  indexed-cellular-gluing = attachment-gluing

  -- The overlap clause is a complete three-dimensional comparison along
  -- EVERY indexed graph edge, not only its two endpoint vertices.
  overlap-edge-restriction : {v w : V} (e : E v w) (u i j : I) →
    pushout-retraction (push (edge e u) i) j ≡ push (edge e u) (i ∧ j)
  overlap-edge-restriction e u i j k = push (edge e u) (i ∧ j)

  -- A square's full attachment cylinder survives the gluing inverse.
  -- As b ranges over Boundary2, this includes all four edge restrictions.
  indexed-right-boundary-return : (s : SR) (b : Boundary2) →
    PathP (λ j → push (right-attaching s b) j ≡ inr (cell s (inc b)))
      (λ i → glue-backward (right-include (attach s b i)))
      (cong inr (attach s b))
  indexed-right-boundary-return = right-attachment-return
