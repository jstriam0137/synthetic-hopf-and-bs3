{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.StarCharts where

-- Exact native charts for the three original vertex stars.  The labels,
-- boundary incidences and both closed-cap inclusions are checked literally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; True; toWitness) renaming (_≟_ to discreteBool)
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.S1 using (S¹)
import SyntheticGeometry.Cellular.FlagSubcomplex as Sub
import SyntheticGeometry.Cellular.ColoredCaps as C
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as G
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.VertexLinks as K
import SyntheticGeometry.BS3.Octahedral.StarTable as Table
import SyntheticGeometry.BS3.Octahedral.StarPolygons as Polygon
import SyntheticGeometry.BS3.Octahedral.StarSymmetry as Symmetry
import SyntheticGeometry.BS3.Octahedral.StarCaps.CornerPlus.Subcomplex as CornerPlus
import SyntheticGeometry.BS3.Octahedral.StarCaps.CornerMinus.Subcomplex as CornerMinus
import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddlePlus.Subcomplex as MiddlePlus
import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Subcomplex as MiddleMinus
import SyntheticGeometry.BS3.Octahedral.StarCaps.FacePlus.Subcomplex as FacePlus
import SyntheticGeometry.BS3.Octahedral.StarCaps.FaceMinus.Subcomplex as FaceMinus

-- A vertex has one, two or three signs. Each of the three edge shapes
-- has an axis and three signs. Enumerate these coordinates once, so each
-- chart records only the positions lying on its equator.
private
  open import SyntheticGeometry.Octahedral.SignedFlags using (Axis; x₀; x₁; x₂)
  open import SyntheticGeometry.Octahedral.FlagCoordinates
    using (Bits; corner; midpoint; facepoint; corner-mid; mid-face; corner-face)

  Axes : (Axis → Type) → Type
  Axes P = P x₀ × P x₁ × P x₂

  by-axis : (P : Axis → Type) → Axes P → (i : Axis) → P i
  by-axis P (first , _ , _) x₀ = first
  by-axis P (_ , second , _) x₁ = second
  by-axis P (_ , _ , third) x₂ = third

  Signs : (Bool → Type) → Type
  Signs P = P false × P true

  by-sign : (P : Bool → Type) → Signs P → (s : Bool) → P s
  by-sign P row false = fst row
  by-sign P row true = snd row

  SignPair : (Bool → Bool → Type) → Type
  SignPair P = Signs λ s → Signs (P s)

  by-square : (P : Bool → Bool → Type) → SignPair P → (s t : Bool) → P s t
  by-square P row s = by-sign (P s) (by-sign (λ x → Signs (P x)) row s)

  SignTriple : (Bits → Type) → Type
  SignTriple P = Signs λ s → SignPair λ t u → P (s , t , u)

  by-cube : (P : Bits → Type) → SignTriple P → (b : Bits) → P b
  by-cube P row (s , t , u) =
    by-square (λ y z → P (s , y , z)) (by-sign (λ x → SignPair λ y z → P (x , y , z)) row s) t u

  VertexTable : (N.Vertex → Type) → Type
  VertexTable P =
      Axes (λ i → Signs λ s → P (corner i s))
    × Axes (λ i → SignPair λ s t → P (midpoint i s t))
    × SignTriple (λ b → P (facepoint b))

  by-vertex : (P : N.Vertex → Type) → VertexTable P → (v : N.Vertex) → P v
  by-vertex P (corners , mids , faces) (corner i s) =
    by-sign (λ x → P (corner i x)) (by-axis (λ j → Signs λ x → P (corner j x)) corners i) s
  by-vertex P (corners , mids , faces) (midpoint i s t) =
    by-square (λ x y → P (midpoint i x y)) (by-axis (λ j → SignPair λ x y → P (midpoint j x y)) mids i) s t
  by-vertex P (corners , mids , faces) (facepoint b) = by-cube (λ x → P (facepoint x)) faces b

  Rows : (Axis → Bits → Type) → Type
  Rows P = Axes λ i → SignTriple (P i)

  at-row : (P : Axis → Bits → Type) → Rows P → (i : Axis) (b : Bits) → P i b
  at-row P row i = by-cube (P i) (by-axis (λ j → SignTriple (P j)) row i)

  corner-edge : Axis → Bits → N.Edge
  corner-edge i (s , t , u) = corner-mid i s t u

  by-edge : (P : N.Edge → Type)
    → Rows (λ i b → P (corner-edge i b))
    → Rows (λ i b → P (mid-face b i))
    → Rows (λ i b → P (corner-face b i))
    → (e : N.Edge) → P e
  by-edge P front side diag (corner-mid i s t u) =
    at-row (λ j b → P (corner-edge j b)) front i (s , t , u)
  by-edge P front side diag (mid-face b i) = at-row (λ j x → P (mid-face x j)) side i b
  by-edge P front side diag (corner-face b i) = at-row (λ j x → P (corner-face x j)) diag i b

  -- A cap-interior cell carries no data. At each equatorial cell we give
  -- a polygon index and check that its image has exactly this coordinate.
  OnRim : C.cap_label Bool → Type → Type
  OnRim (inl _) R = Unit
  OnRim (inr _) R = R

  read-rim : {R : Type} (c : C.cap_label Bool) → OnRim c R → c ≡ inr tt → R
  read-rim (inl b) _ p = Empty.rec (Sum.⊎Path.inl≢inr b tt p)
  read-rim (inr _) entry _ = entry

  module Inverse {Index Name : Type} (colour : Index → C.cap_label Bool)
    (embed : Name → C.Partition.zero isSetBool colour) where
    module Rim = C.Partition isSetBool colour

    Location : Index → Type
    Location i = Σ[ name ∈ Name ] fst (embed name) ≡ i

    Row : Index → Type
    Row i = OnRim (colour i) (Location i)

    locate : ((i : Index) → Row i) → (x : Rim.zero) → Location (fst x)
    locate table (i , p) = read-rim {R = Location i} (colour i) (table i) p

    decode : ((i : Index) → Row i) → Rim.zero → Name
    decode table x = fst (locate table x)

    rim-path : {x y : Rim.zero} → fst x ≡ fst y → x ≡ y
    rim-path = Σ≡Prop (λ i → Rim.label-set (colour i) (inr tt))

    recover : (table : (i : Index) → Row i) (x : Rim.zero) → embed (decode table x) ≡ x
    recover table x = rim-path (snd (locate table x))

  -- Every triple of signs on a given axis is interior in these blocks.
  -- In each chart only one kind of edge can join two equatorial vertices.
  interior : SignTriple (λ _ → Unit)
  interior = ((tt , tt) , tt , tt) , (tt , tt) , tt , tt

  off-rim : Rows (λ _ _ → Unit)
  off-rim = interior , interior , interior

  -- All six cap comparisons have the same finite domain. A single
  -- certificate of units is accepted when the two Boolean
  -- membership functions agree at every coordinate.
  all-vertices : VertexTable (λ _ → Unit)
  all-vertices = ((tt , tt) , (tt , tt) , (tt , tt)) ,
    (((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))) ,
    interior

  compare-cap : (f g : N.Vertex → Bool)
    → VertexTable (λ v → True (discreteBool (f v) (g v))) → (v : N.Vertex) → f v ≡ g v
  compare-cap f g tests v = toWitness {Q = discreteBool (f v) (g v)}
    (by-vertex (λ w → True (discreteBool (f w) (g w))) tests v)

module Corner where
  open Polygon.Eight
  label = Table.label N.V-v01
  module Sorted = C.Sorted isSetBool N.presentation N.set-vertices label
    (Table.edge-ok N.V-v01) (Table.face-ok N.V-v01)
    using (module Vertices; module Edges; edge-label; left; right; Equator)
  actual : G.Diagram ℓ-zero
  G.Vertices actual = Sorted.Vertices.zero
  G.Edges actual = Sorted.Edges.zero
  G.source actual = Sorted.left
  G.target actual = Sorted.right

  node-in : Node → Sorted.Vertices.zero
  node-in n0 = N.V-f100 , refl
  node-in n1 = N.V-e210 , refl
  node-in n2 = N.V-f101 , refl
  node-in n3 = N.V-e111 , refl
  node-in n4 = N.V-f111 , refl
  node-in n5 = N.V-e211 , refl
  node-in n6 = N.V-f110 , refl
  node-in n7 = N.V-e110 , refl

  private
    module Nodes = Inverse label node-in

    node-table : (i : N.Vertex) → Nodes.Row i
    node-table = by-vertex Nodes.Row
      ( ((tt , tt) , (tt , tt) , (tt , tt))
      , ( ((tt , tt) , (tt , tt))
        , ((tt , tt) , ((n7 , refl) , (n3 , refl)))
        , ((tt , tt) , ((n1 , refl) , (n5 , refl))) )
      , (((tt , tt) , (tt , tt)) , (((n0 , refl) , (n2 , refl)) , ((n6 , refl) , (n4 , refl)))) )

  node-out : Sorted.Vertices.zero → Node
  node-out = Nodes.decode node-table

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section = Nodes.recover node-table

  node-retraction : (x : Node) → node-out (node-in x) ≡ x
  node-retraction n0 = refl
  node-retraction n1 = refl
  node-retraction n2 = refl
  node-retraction n3 = refl
  node-retraction n4 = refl
  node-retraction n5 = refl
  node-retraction n6 = refl
  node-retraction n7 = refl

  node-equiv : Node ≃ Sorted.Vertices.zero
  node-equiv = isoToEquiv (iso node-in node-out node-section node-retraction)

  arc-in : Arc → Sorted.Edges.zero
  arc-in b0 = N.E-b1002 , refl
  arc-in b1 = N.E-b1012 , refl
  arc-in b2 = N.E-b1011 , refl
  arc-in b3 = N.E-b1111 , refl
  arc-in b4 = N.E-b1112 , refl
  arc-in b5 = N.E-b1102 , refl
  arc-in b6 = N.E-b1101 , refl
  arc-in b7 = N.E-b1001 , refl

  private
    module Arcs = Inverse Sorted.edge-label arc-in

    arc-table : (i : N.Edge) → Arcs.Row i
    arc-table = by-edge Arcs.Row
        off-rim
        ( interior
        , (((tt , tt) , (tt , tt)) , (((b7 , refl) , (b2 , refl)) , ((b6 , refl) , (b3 , refl))))
        , (((tt , tt) , (tt , tt)) , (((b0 , refl) , (b1 , refl)) , ((b5 , refl) , (b4 , refl)))) )
        off-rim

  arc-out : Sorted.Edges.zero → Arc
  arc-out = Arcs.decode arc-table

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section = Arcs.recover arc-table

  arc-retraction : (x : Arc) → arc-out (arc-in x) ≡ x
  arc-retraction b0 = refl
  arc-retraction b1 = refl
  arc-retraction b2 = refl
  arc-retraction b3 = refl
  arc-retraction b4 = refl
  arc-retraction b5 = refl
  arc-retraction b6 = refl
  arc-retraction b7 = refl

  arc-equiv : Arc ≃ Sorted.Edges.zero
  arc-equiv = isoToEquiv (iso arc-in arc-out arc-section arc-retraction)

  left-natural : (b : Arc) → node-in (source b) ≡ Sorted.left (arc-in b)
  left-natural b0 = Nodes.rim-path refl
  left-natural b1 = Nodes.rim-path refl
  left-natural b2 = Nodes.rim-path refl
  left-natural b3 = Nodes.rim-path refl
  left-natural b4 = Nodes.rim-path refl
  left-natural b5 = Nodes.rim-path refl
  left-natural b6 = Nodes.rim-path refl
  left-natural b7 = Nodes.rim-path refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Nodes.rim-path refl
  right-natural b1 = Nodes.rim-path refl
  right-natural b2 = Nodes.rim-path refl
  right-natural b3 = Nodes.rim-path refl
  right-natural b4 = Nodes.rim-path refl
  right-natural b5 = Nodes.rim-path refl
  right-natural b6 = Nodes.rim-path refl
  right-natural b7 = Nodes.rim-path refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → CornerPlus.keep v ≡ C.keep discreteBool label true v
  keep-true = compare-cap CornerPlus.keep (C.keep discreteBool label true) all-vertices

  keep-false : (v : N.Vertex) → CornerMinus.keep v ≡ C.keep discreteBool label false v
  keep-false = compare-cap CornerMinus.keep (C.keep discreteBool label false) all-vertices

  abstract
    disks : (b : Bool) → isContr (Sub.Subcomplex.Realization N.presentation (C.keep discreteBool label b))
    disks true = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-true) CornerPlus.closed-cap-contractible
    disks false = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-false) CornerMinus.closed-cap-contractible

    certificate : K.Star N.presentation N.V-v01
    certificate = N.set-vertices , K.star-witness N.presentation N.set-vertices N.V-v01
      label (Table.code N.V-v01)
      (Table.edge-ok N.V-v01 , Table.face-ok N.V-v01 , disks , PT.∣ equator-circle ∣₁)

module Middle where
  open Polygon.Four
  label = Table.label N.V-e011
  module Sorted = C.Sorted isSetBool N.presentation N.set-vertices label
    (Table.edge-ok N.V-e011) (Table.face-ok N.V-e011)
    using (module Vertices; module Edges; edge-label; left; right; Equator)
  actual : G.Diagram ℓ-zero
  G.Vertices actual = Sorted.Vertices.zero
  G.Edges actual = Sorted.Edges.zero
  G.source actual = Sorted.left
  G.target actual = Sorted.right

  node-in : Node → Sorted.Vertices.zero
  node-in n0 = N.V-f011 , refl
  node-in n1 = N.V-v21 , refl
  node-in n2 = N.V-f111 , refl
  node-in n3 = N.V-v11 , refl

  private
    module Nodes = Inverse label node-in

    node-table : (i : N.Vertex) → Nodes.Row i
    node-table = by-vertex Nodes.Row
      ( ((tt , tt) , (tt , (n3 , refl)) , (tt , (n1 , refl)))
      , (((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))
      , (((tt , tt) , (tt , (n0 , refl))) , ((tt , tt) , (tt , (n2 , refl)))) )

  node-out : Sorted.Vertices.zero → Node
  node-out = Nodes.decode node-table

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section = Nodes.recover node-table

  node-retraction : (x : Node) → node-out (node-in x) ≡ x
  node-retraction n0 = refl
  node-retraction n1 = refl
  node-retraction n2 = refl
  node-retraction n3 = refl

  node-equiv : Node ≃ Sorted.Vertices.zero
  node-equiv = isoToEquiv (iso node-in node-out node-section node-retraction)

  arc-in : Arc → Sorted.Edges.zero
  arc-in b0 = N.E-c0112 , refl
  arc-in b1 = N.E-c1112 , refl
  arc-in b2 = N.E-c1111 , refl
  arc-in b3 = N.E-c0111 , refl

  private
    module Arcs = Inverse Sorted.edge-label arc-in

    arc-table : (i : N.Edge) → Arcs.Row i
    arc-table = by-edge Arcs.Row
        off-rim
        off-rim
        ( interior
        , (((tt , tt) , (tt , (b3 , refl))) , ((tt , tt) , (tt , (b2 , refl))))
        , (((tt , tt) , (tt , (b0 , refl))) , ((tt , tt) , (tt , (b1 , refl)))) )

  arc-out : Sorted.Edges.zero → Arc
  arc-out = Arcs.decode arc-table

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section = Arcs.recover arc-table

  arc-retraction : (x : Arc) → arc-out (arc-in x) ≡ x
  arc-retraction b0 = refl
  arc-retraction b1 = refl
  arc-retraction b2 = refl
  arc-retraction b3 = refl

  arc-equiv : Arc ≃ Sorted.Edges.zero
  arc-equiv = isoToEquiv (iso arc-in arc-out arc-section arc-retraction)

  left-natural : (b : Arc) → node-in (source b) ≡ Sorted.left (arc-in b)
  left-natural b0 = Nodes.rim-path refl
  left-natural b1 = Nodes.rim-path refl
  left-natural b2 = Nodes.rim-path refl
  left-natural b3 = Nodes.rim-path refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Nodes.rim-path refl
  right-natural b1 = Nodes.rim-path refl
  right-natural b2 = Nodes.rim-path refl
  right-natural b3 = Nodes.rim-path refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → MiddlePlus.keep v ≡ C.keep discreteBool label true v
  keep-true = compare-cap MiddlePlus.keep (C.keep discreteBool label true) all-vertices

  keep-false : (v : N.Vertex) → MiddleMinus.keep v ≡ C.keep discreteBool label false v
  keep-false = compare-cap MiddleMinus.keep (C.keep discreteBool label false) all-vertices

  abstract
    disks : (b : Bool) → isContr (Sub.Subcomplex.Realization N.presentation (C.keep discreteBool label b))
    disks true = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-true) MiddlePlus.closed-cap-contractible
    disks false = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-false) MiddleMinus.closed-cap-contractible

    certificate : K.Star N.presentation N.V-e011
    certificate = N.set-vertices , K.star-witness N.presentation N.set-vertices N.V-e011
      label (Table.code N.V-e011)
      (Table.edge-ok N.V-e011 , Table.face-ok N.V-e011 , disks , PT.∣ equator-circle ∣₁)

module Face where
  open Polygon.Six
  label = Table.label N.V-f111
  module Sorted = C.Sorted isSetBool N.presentation N.set-vertices label
    (Table.edge-ok N.V-f111) (Table.face-ok N.V-f111)
    using (module Vertices; module Edges; edge-label; left; right; Equator)
  actual : G.Diagram ℓ-zero
  G.Vertices actual = Sorted.Vertices.zero
  G.Edges actual = Sorted.Edges.zero
  G.source actual = Sorted.left
  G.target actual = Sorted.right

  node-in : Node → Sorted.Vertices.zero
  node-in n0 = N.V-e011 , refl
  node-in n1 = N.V-v21 , refl
  node-in n2 = N.V-e111 , refl
  node-in n3 = N.V-v01 , refl
  node-in n4 = N.V-e211 , refl
  node-in n5 = N.V-v11 , refl

  private
    module Nodes = Inverse label node-in

    node-table : (i : N.Vertex) → Nodes.Row i
    node-table = by-vertex Nodes.Row
      ( ((tt , (n3 , refl)) , (tt , (n5 , refl)) , (tt , (n1 , refl)))
      , (((tt , tt) , (tt , (n0 , refl))) , ((tt , tt) , (tt , (n2 , refl))) , ((tt , tt) , (tt , (n4 , refl))))
      , interior )

  node-out : Sorted.Vertices.zero → Node
  node-out = Nodes.decode node-table

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section = Nodes.recover node-table

  node-retraction : (x : Node) → node-out (node-in x) ≡ x
  node-retraction n0 = refl
  node-retraction n1 = refl
  node-retraction n2 = refl
  node-retraction n3 = refl
  node-retraction n4 = refl
  node-retraction n5 = refl

  node-equiv : Node ≃ Sorted.Vertices.zero
  node-equiv = isoToEquiv (iso node-in node-out node-section node-retraction)

  arc-in : Arc → Sorted.Edges.zero
  arc-in b0 = N.E-a0112 , refl
  arc-in b1 = N.E-a1112 , refl
  arc-in b2 = N.E-a1110 , refl
  arc-in b3 = N.E-a2110 , refl
  arc-in b4 = N.E-a2111 , refl
  arc-in b5 = N.E-a0111 , refl

  private
    module Arcs = Inverse Sorted.edge-label arc-in

    arc-table : (i : N.Edge) → Arcs.Row i
    arc-table = by-edge Arcs.Row
        ( (((tt , tt) , (tt , tt)) , ((tt , tt) , ((b5 , refl) , (b0 , refl))))
        , (((tt , tt) , (tt , tt)) , ((tt , tt) , ((b2 , refl) , (b1 , refl))))
        , (((tt , tt) , (tt , tt)) , ((tt , tt) , ((b3 , refl) , (b4 , refl)))) )
        off-rim
        off-rim

  arc-out : Sorted.Edges.zero → Arc
  arc-out = Arcs.decode arc-table

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section = Arcs.recover arc-table

  arc-retraction : (x : Arc) → arc-out (arc-in x) ≡ x
  arc-retraction b0 = refl
  arc-retraction b1 = refl
  arc-retraction b2 = refl
  arc-retraction b3 = refl
  arc-retraction b4 = refl
  arc-retraction b5 = refl

  arc-equiv : Arc ≃ Sorted.Edges.zero
  arc-equiv = isoToEquiv (iso arc-in arc-out arc-section arc-retraction)

  left-natural : (b : Arc) → node-in (source b) ≡ Sorted.left (arc-in b)
  left-natural b0 = Nodes.rim-path refl
  left-natural b1 = Nodes.rim-path refl
  left-natural b2 = Nodes.rim-path refl
  left-natural b3 = Nodes.rim-path refl
  left-natural b4 = Nodes.rim-path refl
  left-natural b5 = Nodes.rim-path refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Nodes.rim-path refl
  right-natural b1 = Nodes.rim-path refl
  right-natural b2 = Nodes.rim-path refl
  right-natural b3 = Nodes.rim-path refl
  right-natural b4 = Nodes.rim-path refl
  right-natural b5 = Nodes.rim-path refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → FacePlus.keep v ≡ C.keep discreteBool label true v
  keep-true = compare-cap FacePlus.keep (C.keep discreteBool label true) all-vertices

  keep-false : (v : N.Vertex) → FaceMinus.keep v ≡ C.keep discreteBool label false v
  keep-false = compare-cap FaceMinus.keep (C.keep discreteBool label false) all-vertices

  abstract
    disks : (b : Bool) → isContr (Sub.Subcomplex.Realization N.presentation (C.keep discreteBool label b))
    disks true = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-true) FacePlus.closed-cap-contractible
    disks false = subst (λ k → isContr (Sub.Subcomplex.Realization N.presentation k))
      (funExt keep-false) FaceMinus.closed-cap-contractible

    certificate : K.Star N.presentation N.V-f111
    certificate = N.set-vertices , K.star-witness N.presentation N.set-vertices N.V-f111
      label (Table.code N.V-f111)
      (Table.edge-ok N.V-f111 , Table.face-ok N.V-f111 , disks , PT.∣ equator-circle ∣₁)

abstract
  all-stars : (v : N.Vertex) → K.Star N.presentation v
  all-stars = Symmetry.Induction.induction K.Star Corner.certificate Middle.certificate Face.certificate
