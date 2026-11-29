{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.StarCharts where

-- Exact native charts for the three original vertex stars.  The labels,
-- boundary incidences and both closed-cap inclusions are checked literally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; isSetBool) renaming (_≟_ to discreteBool)
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.S1 using (S¹)
import SyntheticGeometry.Cellular.FlagPresentation as P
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

  node-out : Sorted.Vertices.zero → Node
  node-out (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v01 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  node-out (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v11 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v21 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e110 , p) = n7
  node-out (N.V-e111 , p) = n3
  node-out (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e210 , p) = n1
  node-out (N.V-e211 , p) = n5
  node-out (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f100 , p) = n0
  node-out (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f110 , p) = n6
  node-out (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f101 , p) = n2
  node-out (N.V-f011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f111 , p) = n4

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v01 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  node-section (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v11 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v21 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e110 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e111 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e210 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e211 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f100 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f110 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f101 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f111 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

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

  arc-out : Sorted.Edges.zero → Arc
  arc-out (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a2111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1001 , p) = b7
  arc-out (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1002 , p) = b0
  arc-out (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1101 , p) = b6
  arc-out (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1102 , p) = b5
  arc-out (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1011 , p) = b2
  arc-out (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1012 , p) = b1
  arc-out (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1111 , p) = b3
  arc-out (N.E-c1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1112 , p) = b4
  arc-out (N.E-c1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a2111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1001 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1002 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1101 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1102 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1011 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1012 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1111 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1112 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-c1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)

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
  left-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b4 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b5 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b6 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b7 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b4 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b5 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b6 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b7 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → CornerPlus.keep v ≡ C.keep discreteBool label true v
  keep-true N.V-v00 = refl
  keep-true N.V-v01 = refl
  keep-true N.V-v10 = refl
  keep-true N.V-v11 = refl
  keep-true N.V-v20 = refl
  keep-true N.V-v21 = refl
  keep-true N.V-e000 = refl
  keep-true N.V-e001 = refl
  keep-true N.V-e010 = refl
  keep-true N.V-e011 = refl
  keep-true N.V-e100 = refl
  keep-true N.V-e101 = refl
  keep-true N.V-e110 = refl
  keep-true N.V-e111 = refl
  keep-true N.V-e200 = refl
  keep-true N.V-e201 = refl
  keep-true N.V-e210 = refl
  keep-true N.V-e211 = refl
  keep-true N.V-f000 = refl
  keep-true N.V-f100 = refl
  keep-true N.V-f010 = refl
  keep-true N.V-f110 = refl
  keep-true N.V-f001 = refl
  keep-true N.V-f101 = refl
  keep-true N.V-f011 = refl
  keep-true N.V-f111 = refl

  keep-false : (v : N.Vertex) → CornerMinus.keep v ≡ C.keep discreteBool label false v
  keep-false N.V-v00 = refl
  keep-false N.V-v01 = refl
  keep-false N.V-v10 = refl
  keep-false N.V-v11 = refl
  keep-false N.V-v20 = refl
  keep-false N.V-v21 = refl
  keep-false N.V-e000 = refl
  keep-false N.V-e001 = refl
  keep-false N.V-e010 = refl
  keep-false N.V-e011 = refl
  keep-false N.V-e100 = refl
  keep-false N.V-e101 = refl
  keep-false N.V-e110 = refl
  keep-false N.V-e111 = refl
  keep-false N.V-e200 = refl
  keep-false N.V-e201 = refl
  keep-false N.V-e210 = refl
  keep-false N.V-e211 = refl
  keep-false N.V-f000 = refl
  keep-false N.V-f100 = refl
  keep-false N.V-f010 = refl
  keep-false N.V-f110 = refl
  keep-false N.V-f001 = refl
  keep-false N.V-f101 = refl
  keep-false N.V-f011 = refl
  keep-false N.V-f111 = refl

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

  node-out : Sorted.Vertices.zero → Node
  node-out (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v01 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v11 , p) = n3
  node-out (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v21 , p) = n1
  node-out (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e011 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  node-out (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e210 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e211 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f011 , p) = n0
  node-out (N.V-f111 , p) = n2

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v01 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v11 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v21 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e011 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  node-section (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e210 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e211 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f011 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f111 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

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

  arc-out : Sorted.Edges.zero → Arc
  arc-out (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0111 , p) = b3
  arc-out (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0112 , p) = b0
  arc-out (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1111 , p) = b2
  arc-out (N.E-b1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1112 , p) = b1

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0111 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0112 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1111 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-b1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1112 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl

  arc-retraction : (x : Arc) → arc-out (arc-in x) ≡ x
  arc-retraction b0 = refl
  arc-retraction b1 = refl
  arc-retraction b2 = refl
  arc-retraction b3 = refl

  arc-equiv : Arc ≃ Sorted.Edges.zero
  arc-equiv = isoToEquiv (iso arc-in arc-out arc-section arc-retraction)

  left-natural : (b : Arc) → node-in (source b) ≡ Sorted.left (arc-in b)
  left-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → MiddlePlus.keep v ≡ C.keep discreteBool label true v
  keep-true N.V-v00 = refl
  keep-true N.V-v01 = refl
  keep-true N.V-v10 = refl
  keep-true N.V-v11 = refl
  keep-true N.V-v20 = refl
  keep-true N.V-v21 = refl
  keep-true N.V-e000 = refl
  keep-true N.V-e001 = refl
  keep-true N.V-e010 = refl
  keep-true N.V-e011 = refl
  keep-true N.V-e100 = refl
  keep-true N.V-e101 = refl
  keep-true N.V-e110 = refl
  keep-true N.V-e111 = refl
  keep-true N.V-e200 = refl
  keep-true N.V-e201 = refl
  keep-true N.V-e210 = refl
  keep-true N.V-e211 = refl
  keep-true N.V-f000 = refl
  keep-true N.V-f100 = refl
  keep-true N.V-f010 = refl
  keep-true N.V-f110 = refl
  keep-true N.V-f001 = refl
  keep-true N.V-f101 = refl
  keep-true N.V-f011 = refl
  keep-true N.V-f111 = refl

  keep-false : (v : N.Vertex) → MiddleMinus.keep v ≡ C.keep discreteBool label false v
  keep-false N.V-v00 = refl
  keep-false N.V-v01 = refl
  keep-false N.V-v10 = refl
  keep-false N.V-v11 = refl
  keep-false N.V-v20 = refl
  keep-false N.V-v21 = refl
  keep-false N.V-e000 = refl
  keep-false N.V-e001 = refl
  keep-false N.V-e010 = refl
  keep-false N.V-e011 = refl
  keep-false N.V-e100 = refl
  keep-false N.V-e101 = refl
  keep-false N.V-e110 = refl
  keep-false N.V-e111 = refl
  keep-false N.V-e200 = refl
  keep-false N.V-e201 = refl
  keep-false N.V-e210 = refl
  keep-false N.V-e211 = refl
  keep-false N.V-f000 = refl
  keep-false N.V-f100 = refl
  keep-false N.V-f010 = refl
  keep-false N.V-f110 = refl
  keep-false N.V-f001 = refl
  keep-false N.V-f101 = refl
  keep-false N.V-f011 = refl
  keep-false N.V-f111 = refl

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

  node-out : Sorted.Vertices.zero → Node
  node-out (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v01 , p) = n3
  node-out (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v11 , p) = n5
  node-out (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-v21 , p) = n1
  node-out (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e011 , p) = n0
  node-out (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e111 , p) = n2
  node-out (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e210 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-e211 , p) = n4
  node-out (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-out (N.V-f111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)

  node-section : (x : Sorted.Vertices.zero) → node-in (node-out x) ≡ x
  node-section (N.V-v00 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v01 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-v10 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v11 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-v20 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-v21 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e011 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e111 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-e200 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e201 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e210 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-e211 , p) = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  node-section (N.V-f000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  node-section (N.V-f111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)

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

  arc-out : Sorted.Edges.zero → Arc
  arc-out (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a0111 , p) = b5
  arc-out (N.E-a0112 , p) = b0
  arc-out (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a1110 , p) = b2
  arc-out (N.E-a1112 , p) = b1
  arc-out (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-a2110 , p) = b3
  arc-out (N.E-a2111 , p) = b4
  arc-out (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-c0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-out (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-c1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-b1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-out (N.E-c1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)

  arc-section : (x : Sorted.Edges.zero) → arc-in (arc-out x) ≡ x
  arc-section (N.E-a0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a0111 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-a0112 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-a1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a1110 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-a1112 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-a2000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-a2110 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-a2111 , p) = Σ≡Prop (λ e → Sorted.Edges.label-set (Sorted.edge-label e) (inr tt)) refl
  arc-section (N.E-b0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1000 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1001 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1002 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1100 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1101 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1102 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1010 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1011 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c1012 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0110 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0111 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-c0112 , p) = Empty.rec (Sum.⊎Path.inl≢inr false tt p)
  arc-section (N.E-b1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-c1110 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-c1111 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-b1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)
  arc-section (N.E-c1112 , p) = Empty.rec (Sum.⊎Path.inl≢inr true tt p)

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
  left-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b4 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  left-natural b5 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  right-natural : (b : Arc) → node-in (target b) ≡ Sorted.right (arc-in b)
  right-natural b0 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b1 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b2 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b3 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b4 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl
  right-natural b5 = Σ≡Prop (λ v → Sorted.Vertices.label-set (label v) (inr tt)) refl

  module Relabel = G.Relabel diagram actual node-equiv arc-equiv left-natural right-natural
    using (equivalence)
  abstract
    equator-circle : Sorted.Equator ≃ S¹
    equator-circle = compEquiv (invEquiv Relabel.equivalence) circle

  keep-true : (v : N.Vertex) → FacePlus.keep v ≡ C.keep discreteBool label true v
  keep-true N.V-v00 = refl
  keep-true N.V-v01 = refl
  keep-true N.V-v10 = refl
  keep-true N.V-v11 = refl
  keep-true N.V-v20 = refl
  keep-true N.V-v21 = refl
  keep-true N.V-e000 = refl
  keep-true N.V-e001 = refl
  keep-true N.V-e010 = refl
  keep-true N.V-e011 = refl
  keep-true N.V-e100 = refl
  keep-true N.V-e101 = refl
  keep-true N.V-e110 = refl
  keep-true N.V-e111 = refl
  keep-true N.V-e200 = refl
  keep-true N.V-e201 = refl
  keep-true N.V-e210 = refl
  keep-true N.V-e211 = refl
  keep-true N.V-f000 = refl
  keep-true N.V-f100 = refl
  keep-true N.V-f010 = refl
  keep-true N.V-f110 = refl
  keep-true N.V-f001 = refl
  keep-true N.V-f101 = refl
  keep-true N.V-f011 = refl
  keep-true N.V-f111 = refl

  keep-false : (v : N.Vertex) → FaceMinus.keep v ≡ C.keep discreteBool label false v
  keep-false N.V-v00 = refl
  keep-false N.V-v01 = refl
  keep-false N.V-v10 = refl
  keep-false N.V-v11 = refl
  keep-false N.V-v20 = refl
  keep-false N.V-v21 = refl
  keep-false N.V-e000 = refl
  keep-false N.V-e001 = refl
  keep-false N.V-e010 = refl
  keep-false N.V-e011 = refl
  keep-false N.V-e100 = refl
  keep-false N.V-e101 = refl
  keep-false N.V-e110 = refl
  keep-false N.V-e111 = refl
  keep-false N.V-e200 = refl
  keep-false N.V-e201 = refl
  keep-false N.V-e210 = refl
  keep-false N.V-e211 = refl
  keep-false N.V-f000 = refl
  keep-false N.V-f100 = refl
  keep-false N.V-f010 = refl
  keep-false N.V-f110 = refl
  keep-false N.V-f001 = refl
  keep-false N.V-f101 = refl
  keep-false N.V-f011 = refl
  keep-false N.V-f111 = refl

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
