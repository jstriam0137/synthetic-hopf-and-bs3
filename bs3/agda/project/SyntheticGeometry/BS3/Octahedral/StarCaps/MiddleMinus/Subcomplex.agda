{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Subcomplex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.BS3.Cellular.FlagSubcomplex
import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Presentation as Q
open import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Contraction

keep : N.Vertex → Bool
keep N.V-v00 = true
keep N.V-v01 = true
keep N.V-v10 = true
keep N.V-v11 = true
keep N.V-v20 = true
keep N.V-v21 = true
keep N.V-e000 = true
keep N.V-e001 = true
keep N.V-e010 = true
keep N.V-e011 = false
keep N.V-e100 = true
keep N.V-e101 = true
keep N.V-e110 = true
keep N.V-e111 = true
keep N.V-e200 = true
keep N.V-e201 = true
keep N.V-e210 = true
keep N.V-e211 = true
keep N.V-f000 = true
keep N.V-f100 = true
keep N.V-f010 = true
keep N.V-f110 = true
keep N.V-f001 = true
keep N.V-f101 = true
keep N.V-f011 = true
keep N.V-f111 = true

module Sub = Subcomplex N.presentation keep
private module Images = Sub.CellImages Q.presentation

include-vertex : Q.Vertex → Sub.Vertices
include-vertex Q.V-v00 = N.V-v00 , refl
include-vertex Q.V-v01 = N.V-v01 , refl
include-vertex Q.V-v10 = N.V-v10 , refl
include-vertex Q.V-v11 = N.V-v11 , refl
include-vertex Q.V-v20 = N.V-v20 , refl
include-vertex Q.V-v21 = N.V-v21 , refl
include-vertex Q.V-e000 = N.V-e000 , refl
include-vertex Q.V-e001 = N.V-e001 , refl
include-vertex Q.V-e010 = N.V-e010 , refl
include-vertex Q.V-e100 = N.V-e100 , refl
include-vertex Q.V-e101 = N.V-e101 , refl
include-vertex Q.V-e110 = N.V-e110 , refl
include-vertex Q.V-e111 = N.V-e111 , refl
include-vertex Q.V-e200 = N.V-e200 , refl
include-vertex Q.V-e201 = N.V-e201 , refl
include-vertex Q.V-e210 = N.V-e210 , refl
include-vertex Q.V-e211 = N.V-e211 , refl
include-vertex Q.V-f000 = N.V-f000 , refl
include-vertex Q.V-f100 = N.V-f100 , refl
include-vertex Q.V-f010 = N.V-f010 , refl
include-vertex Q.V-f110 = N.V-f110 , refl
include-vertex Q.V-f001 = N.V-f001 , refl
include-vertex Q.V-f101 = N.V-f101 , refl
include-vertex Q.V-f011 = N.V-f011 , refl
include-vertex Q.V-f111 = N.V-f111 , refl

private
  decode-vertex : (x : Sub.Vertices) → Σ[ a ∈ Q.Vertex ] (fst (include-vertex a) ≡ fst x)
  decode-vertex (N.V-v00 , h) = Q.V-v00 , refl
  decode-vertex (N.V-v01 , h) = Q.V-v01 , refl
  decode-vertex (N.V-v10 , h) = Q.V-v10 , refl
  decode-vertex (N.V-v11 , h) = Q.V-v11 , refl
  decode-vertex (N.V-v20 , h) = Q.V-v20 , refl
  decode-vertex (N.V-v21 , h) = Q.V-v21 , refl
  decode-vertex (N.V-e000 , h) = Q.V-e000 , refl
  decode-vertex (N.V-e001 , h) = Q.V-e001 , refl
  decode-vertex (N.V-e010 , h) = Q.V-e010 , refl
  decode-vertex (N.V-e011 , h) = Empty.rec (false≢true (h))
  decode-vertex (N.V-e100 , h) = Q.V-e100 , refl
  decode-vertex (N.V-e101 , h) = Q.V-e101 , refl
  decode-vertex (N.V-e110 , h) = Q.V-e110 , refl
  decode-vertex (N.V-e111 , h) = Q.V-e111 , refl
  decode-vertex (N.V-e200 , h) = Q.V-e200 , refl
  decode-vertex (N.V-e201 , h) = Q.V-e201 , refl
  decode-vertex (N.V-e210 , h) = Q.V-e210 , refl
  decode-vertex (N.V-e211 , h) = Q.V-e211 , refl
  decode-vertex (N.V-f000 , h) = Q.V-f000 , refl
  decode-vertex (N.V-f100 , h) = Q.V-f100 , refl
  decode-vertex (N.V-f010 , h) = Q.V-f010 , refl
  decode-vertex (N.V-f110 , h) = Q.V-f110 , refl
  decode-vertex (N.V-f001 , h) = Q.V-f001 , refl
  decode-vertex (N.V-f101 , h) = Q.V-f101 , refl
  decode-vertex (N.V-f011 , h) = Q.V-f011 , refl
  decode-vertex (N.V-f111 , h) = Q.V-f111 , refl

recover-vertex : Sub.Vertices → Q.Vertex
recover-vertex x = decode-vertex x .fst

vertex-section : (x : Sub.Vertices) → include-vertex (recover-vertex x) ≡ x
vertex-section x = Σ≡Prop Sub.present-prop (decode-vertex x .snd)

vertex-retraction : (x : Q.Vertex) → recover-vertex (include-vertex x) ≡ x
vertex-retraction Q.V-v00 = refl
vertex-retraction Q.V-v01 = refl
vertex-retraction Q.V-v10 = refl
vertex-retraction Q.V-v11 = refl
vertex-retraction Q.V-v20 = refl
vertex-retraction Q.V-v21 = refl
vertex-retraction Q.V-e000 = refl
vertex-retraction Q.V-e001 = refl
vertex-retraction Q.V-e010 = refl
vertex-retraction Q.V-e100 = refl
vertex-retraction Q.V-e101 = refl
vertex-retraction Q.V-e110 = refl
vertex-retraction Q.V-e111 = refl
vertex-retraction Q.V-e200 = refl
vertex-retraction Q.V-e201 = refl
vertex-retraction Q.V-e210 = refl
vertex-retraction Q.V-e211 = refl
vertex-retraction Q.V-f000 = refl
vertex-retraction Q.V-f100 = refl
vertex-retraction Q.V-f010 = refl
vertex-retraction Q.V-f110 = refl
vertex-retraction Q.V-f001 = refl
vertex-retraction Q.V-f101 = refl
vertex-retraction Q.V-f011 = refl
vertex-retraction Q.V-f111 = refl

vertex-equiv : Q.Vertex ≃ Sub.Vertices
vertex-equiv = isoToEquiv (iso include-vertex recover-vertex vertex-section vertex-retraction)

private
  edge-image : (x : Q.Edge) → Images.EdgeImage include-vertex x
  edge-image Q.E-a0001 = (N.E-a0001 , refl , refl) , refl , refl
  edge-image Q.E-a0002 = (N.E-a0002 , refl , refl) , refl , refl
  edge-image Q.E-a0011 = (N.E-a0011 , refl , refl) , refl , refl
  edge-image Q.E-a0012 = (N.E-a0012 , refl , refl) , refl , refl
  edge-image Q.E-a0101 = (N.E-a0101 , refl , refl) , refl , refl
  edge-image Q.E-a0102 = (N.E-a0102 , refl , refl) , refl , refl
  edge-image Q.E-a1000 = (N.E-a1000 , refl , refl) , refl , refl
  edge-image Q.E-a1002 = (N.E-a1002 , refl , refl) , refl , refl
  edge-image Q.E-a1010 = (N.E-a1010 , refl , refl) , refl , refl
  edge-image Q.E-a1012 = (N.E-a1012 , refl , refl) , refl , refl
  edge-image Q.E-a1100 = (N.E-a1100 , refl , refl) , refl , refl
  edge-image Q.E-a1102 = (N.E-a1102 , refl , refl) , refl , refl
  edge-image Q.E-a1110 = (N.E-a1110 , refl , refl) , refl , refl
  edge-image Q.E-a1112 = (N.E-a1112 , refl , refl) , refl , refl
  edge-image Q.E-a2000 = (N.E-a2000 , refl , refl) , refl , refl
  edge-image Q.E-a2001 = (N.E-a2001 , refl , refl) , refl , refl
  edge-image Q.E-a2010 = (N.E-a2010 , refl , refl) , refl , refl
  edge-image Q.E-a2011 = (N.E-a2011 , refl , refl) , refl , refl
  edge-image Q.E-a2100 = (N.E-a2100 , refl , refl) , refl , refl
  edge-image Q.E-a2101 = (N.E-a2101 , refl , refl) , refl , refl
  edge-image Q.E-a2110 = (N.E-a2110 , refl , refl) , refl , refl
  edge-image Q.E-a2111 = (N.E-a2111 , refl , refl) , refl , refl
  edge-image Q.E-b0000 = (N.E-b0000 , refl , refl) , refl , refl
  edge-image Q.E-c0000 = (N.E-c0000 , refl , refl) , refl , refl
  edge-image Q.E-b0001 = (N.E-b0001 , refl , refl) , refl , refl
  edge-image Q.E-c0001 = (N.E-c0001 , refl , refl) , refl , refl
  edge-image Q.E-b0002 = (N.E-b0002 , refl , refl) , refl , refl
  edge-image Q.E-c0002 = (N.E-c0002 , refl , refl) , refl , refl
  edge-image Q.E-b1000 = (N.E-b1000 , refl , refl) , refl , refl
  edge-image Q.E-c1000 = (N.E-c1000 , refl , refl) , refl , refl
  edge-image Q.E-b1001 = (N.E-b1001 , refl , refl) , refl , refl
  edge-image Q.E-c1001 = (N.E-c1001 , refl , refl) , refl , refl
  edge-image Q.E-b1002 = (N.E-b1002 , refl , refl) , refl , refl
  edge-image Q.E-c1002 = (N.E-c1002 , refl , refl) , refl , refl
  edge-image Q.E-b0100 = (N.E-b0100 , refl , refl) , refl , refl
  edge-image Q.E-c0100 = (N.E-c0100 , refl , refl) , refl , refl
  edge-image Q.E-b0101 = (N.E-b0101 , refl , refl) , refl , refl
  edge-image Q.E-c0101 = (N.E-c0101 , refl , refl) , refl , refl
  edge-image Q.E-b0102 = (N.E-b0102 , refl , refl) , refl , refl
  edge-image Q.E-c0102 = (N.E-c0102 , refl , refl) , refl , refl
  edge-image Q.E-b1100 = (N.E-b1100 , refl , refl) , refl , refl
  edge-image Q.E-c1100 = (N.E-c1100 , refl , refl) , refl , refl
  edge-image Q.E-b1101 = (N.E-b1101 , refl , refl) , refl , refl
  edge-image Q.E-c1101 = (N.E-c1101 , refl , refl) , refl , refl
  edge-image Q.E-b1102 = (N.E-b1102 , refl , refl) , refl , refl
  edge-image Q.E-c1102 = (N.E-c1102 , refl , refl) , refl , refl
  edge-image Q.E-b0010 = (N.E-b0010 , refl , refl) , refl , refl
  edge-image Q.E-c0010 = (N.E-c0010 , refl , refl) , refl , refl
  edge-image Q.E-b0011 = (N.E-b0011 , refl , refl) , refl , refl
  edge-image Q.E-c0011 = (N.E-c0011 , refl , refl) , refl , refl
  edge-image Q.E-b0012 = (N.E-b0012 , refl , refl) , refl , refl
  edge-image Q.E-c0012 = (N.E-c0012 , refl , refl) , refl , refl
  edge-image Q.E-b1010 = (N.E-b1010 , refl , refl) , refl , refl
  edge-image Q.E-c1010 = (N.E-c1010 , refl , refl) , refl , refl
  edge-image Q.E-b1011 = (N.E-b1011 , refl , refl) , refl , refl
  edge-image Q.E-c1011 = (N.E-c1011 , refl , refl) , refl , refl
  edge-image Q.E-b1012 = (N.E-b1012 , refl , refl) , refl , refl
  edge-image Q.E-c1012 = (N.E-c1012 , refl , refl) , refl , refl
  edge-image Q.E-c0110 = (N.E-c0110 , refl , refl) , refl , refl
  edge-image Q.E-b0111 = (N.E-b0111 , refl , refl) , refl , refl
  edge-image Q.E-c0111 = (N.E-c0111 , refl , refl) , refl , refl
  edge-image Q.E-b0112 = (N.E-b0112 , refl , refl) , refl , refl
  edge-image Q.E-c0112 = (N.E-c0112 , refl , refl) , refl , refl
  edge-image Q.E-c1110 = (N.E-c1110 , refl , refl) , refl , refl
  edge-image Q.E-b1111 = (N.E-b1111 , refl , refl) , refl , refl
  edge-image Q.E-c1111 = (N.E-c1111 , refl , refl) , refl , refl
  edge-image Q.E-b1112 = (N.E-b1112 , refl , refl) , refl , refl
  edge-image Q.E-c1112 = (N.E-c1112 , refl , refl) , refl , refl

include-edge : Q.Edge → Sub.Edges
include-edge x = edge-image x .fst

private
  decode-edge : (x : Sub.Edges) → Σ[ a ∈ Q.Edge ] (fst (include-edge a) ≡ fst x)
  decode-edge (N.E-a0001 , h) = Q.E-a0001 , refl
  decode-edge (N.E-a0002 , h) = Q.E-a0002 , refl
  decode-edge (N.E-a0011 , h) = Q.E-a0011 , refl
  decode-edge (N.E-a0012 , h) = Q.E-a0012 , refl
  decode-edge (N.E-a0101 , h) = Q.E-a0101 , refl
  decode-edge (N.E-a0102 , h) = Q.E-a0102 , refl
  decode-edge (N.E-a0111 , h) = Empty.rec (false≢true (snd h))
  decode-edge (N.E-a0112 , h) = Empty.rec (false≢true (snd h))
  decode-edge (N.E-a1000 , h) = Q.E-a1000 , refl
  decode-edge (N.E-a1002 , h) = Q.E-a1002 , refl
  decode-edge (N.E-a1010 , h) = Q.E-a1010 , refl
  decode-edge (N.E-a1012 , h) = Q.E-a1012 , refl
  decode-edge (N.E-a1100 , h) = Q.E-a1100 , refl
  decode-edge (N.E-a1102 , h) = Q.E-a1102 , refl
  decode-edge (N.E-a1110 , h) = Q.E-a1110 , refl
  decode-edge (N.E-a1112 , h) = Q.E-a1112 , refl
  decode-edge (N.E-a2000 , h) = Q.E-a2000 , refl
  decode-edge (N.E-a2001 , h) = Q.E-a2001 , refl
  decode-edge (N.E-a2010 , h) = Q.E-a2010 , refl
  decode-edge (N.E-a2011 , h) = Q.E-a2011 , refl
  decode-edge (N.E-a2100 , h) = Q.E-a2100 , refl
  decode-edge (N.E-a2101 , h) = Q.E-a2101 , refl
  decode-edge (N.E-a2110 , h) = Q.E-a2110 , refl
  decode-edge (N.E-a2111 , h) = Q.E-a2111 , refl
  decode-edge (N.E-b0000 , h) = Q.E-b0000 , refl
  decode-edge (N.E-c0000 , h) = Q.E-c0000 , refl
  decode-edge (N.E-b0001 , h) = Q.E-b0001 , refl
  decode-edge (N.E-c0001 , h) = Q.E-c0001 , refl
  decode-edge (N.E-b0002 , h) = Q.E-b0002 , refl
  decode-edge (N.E-c0002 , h) = Q.E-c0002 , refl
  decode-edge (N.E-b1000 , h) = Q.E-b1000 , refl
  decode-edge (N.E-c1000 , h) = Q.E-c1000 , refl
  decode-edge (N.E-b1001 , h) = Q.E-b1001 , refl
  decode-edge (N.E-c1001 , h) = Q.E-c1001 , refl
  decode-edge (N.E-b1002 , h) = Q.E-b1002 , refl
  decode-edge (N.E-c1002 , h) = Q.E-c1002 , refl
  decode-edge (N.E-b0100 , h) = Q.E-b0100 , refl
  decode-edge (N.E-c0100 , h) = Q.E-c0100 , refl
  decode-edge (N.E-b0101 , h) = Q.E-b0101 , refl
  decode-edge (N.E-c0101 , h) = Q.E-c0101 , refl
  decode-edge (N.E-b0102 , h) = Q.E-b0102 , refl
  decode-edge (N.E-c0102 , h) = Q.E-c0102 , refl
  decode-edge (N.E-b1100 , h) = Q.E-b1100 , refl
  decode-edge (N.E-c1100 , h) = Q.E-c1100 , refl
  decode-edge (N.E-b1101 , h) = Q.E-b1101 , refl
  decode-edge (N.E-c1101 , h) = Q.E-c1101 , refl
  decode-edge (N.E-b1102 , h) = Q.E-b1102 , refl
  decode-edge (N.E-c1102 , h) = Q.E-c1102 , refl
  decode-edge (N.E-b0010 , h) = Q.E-b0010 , refl
  decode-edge (N.E-c0010 , h) = Q.E-c0010 , refl
  decode-edge (N.E-b0011 , h) = Q.E-b0011 , refl
  decode-edge (N.E-c0011 , h) = Q.E-c0011 , refl
  decode-edge (N.E-b0012 , h) = Q.E-b0012 , refl
  decode-edge (N.E-c0012 , h) = Q.E-c0012 , refl
  decode-edge (N.E-b1010 , h) = Q.E-b1010 , refl
  decode-edge (N.E-c1010 , h) = Q.E-c1010 , refl
  decode-edge (N.E-b1011 , h) = Q.E-b1011 , refl
  decode-edge (N.E-c1011 , h) = Q.E-c1011 , refl
  decode-edge (N.E-b1012 , h) = Q.E-b1012 , refl
  decode-edge (N.E-c1012 , h) = Q.E-c1012 , refl
  decode-edge (N.E-b0110 , h) = Empty.rec (false≢true (fst h))
  decode-edge (N.E-c0110 , h) = Q.E-c0110 , refl
  decode-edge (N.E-b0111 , h) = Q.E-b0111 , refl
  decode-edge (N.E-c0111 , h) = Q.E-c0111 , refl
  decode-edge (N.E-b0112 , h) = Q.E-b0112 , refl
  decode-edge (N.E-c0112 , h) = Q.E-c0112 , refl
  decode-edge (N.E-b1110 , h) = Empty.rec (false≢true (fst h))
  decode-edge (N.E-c1110 , h) = Q.E-c1110 , refl
  decode-edge (N.E-b1111 , h) = Q.E-b1111 , refl
  decode-edge (N.E-c1111 , h) = Q.E-c1111 , refl
  decode-edge (N.E-b1112 , h) = Q.E-b1112 , refl
  decode-edge (N.E-c1112 , h) = Q.E-c1112 , refl

recover-edge : Sub.Edges → Q.Edge
recover-edge x = decode-edge x .fst

edge-section : (x : Sub.Edges) → include-edge (recover-edge x) ≡ x
edge-section x = Σ≡Prop Sub.edge-prop (decode-edge x .snd)

edge-retraction : (x : Q.Edge) → recover-edge (include-edge x) ≡ x
edge-retraction Q.E-a0001 = refl
edge-retraction Q.E-a0002 = refl
edge-retraction Q.E-a0011 = refl
edge-retraction Q.E-a0012 = refl
edge-retraction Q.E-a0101 = refl
edge-retraction Q.E-a0102 = refl
edge-retraction Q.E-a1000 = refl
edge-retraction Q.E-a1002 = refl
edge-retraction Q.E-a1010 = refl
edge-retraction Q.E-a1012 = refl
edge-retraction Q.E-a1100 = refl
edge-retraction Q.E-a1102 = refl
edge-retraction Q.E-a1110 = refl
edge-retraction Q.E-a1112 = refl
edge-retraction Q.E-a2000 = refl
edge-retraction Q.E-a2001 = refl
edge-retraction Q.E-a2010 = refl
edge-retraction Q.E-a2011 = refl
edge-retraction Q.E-a2100 = refl
edge-retraction Q.E-a2101 = refl
edge-retraction Q.E-a2110 = refl
edge-retraction Q.E-a2111 = refl
edge-retraction Q.E-b0000 = refl
edge-retraction Q.E-c0000 = refl
edge-retraction Q.E-b0001 = refl
edge-retraction Q.E-c0001 = refl
edge-retraction Q.E-b0002 = refl
edge-retraction Q.E-c0002 = refl
edge-retraction Q.E-b1000 = refl
edge-retraction Q.E-c1000 = refl
edge-retraction Q.E-b1001 = refl
edge-retraction Q.E-c1001 = refl
edge-retraction Q.E-b1002 = refl
edge-retraction Q.E-c1002 = refl
edge-retraction Q.E-b0100 = refl
edge-retraction Q.E-c0100 = refl
edge-retraction Q.E-b0101 = refl
edge-retraction Q.E-c0101 = refl
edge-retraction Q.E-b0102 = refl
edge-retraction Q.E-c0102 = refl
edge-retraction Q.E-b1100 = refl
edge-retraction Q.E-c1100 = refl
edge-retraction Q.E-b1101 = refl
edge-retraction Q.E-c1101 = refl
edge-retraction Q.E-b1102 = refl
edge-retraction Q.E-c1102 = refl
edge-retraction Q.E-b0010 = refl
edge-retraction Q.E-c0010 = refl
edge-retraction Q.E-b0011 = refl
edge-retraction Q.E-c0011 = refl
edge-retraction Q.E-b0012 = refl
edge-retraction Q.E-c0012 = refl
edge-retraction Q.E-b1010 = refl
edge-retraction Q.E-c1010 = refl
edge-retraction Q.E-b1011 = refl
edge-retraction Q.E-c1011 = refl
edge-retraction Q.E-b1012 = refl
edge-retraction Q.E-c1012 = refl
edge-retraction Q.E-c0110 = refl
edge-retraction Q.E-b0111 = refl
edge-retraction Q.E-c0111 = refl
edge-retraction Q.E-b0112 = refl
edge-retraction Q.E-c0112 = refl
edge-retraction Q.E-c1110 = refl
edge-retraction Q.E-b1111 = refl
edge-retraction Q.E-c1111 = refl
edge-retraction Q.E-b1112 = refl
edge-retraction Q.E-c1112 = refl

edge-equiv : Q.Edge ≃ Sub.Edges
edge-equiv = isoToEquiv (iso include-edge recover-edge edge-section edge-retraction)

private
  triangle-image : (x : Q.Triangle) → Images.TriangleImage include-edge x
  triangle-image Q.F-t00001 = (N.T-t00001 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00002 = (N.T-t00002 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00010 = (N.T-t00010 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00012 = (N.T-t00012 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00020 = (N.T-t00020 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00021 = (N.T-t00021 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10001 = (N.T-t10001 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10002 = (N.T-t10002 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10010 = (N.T-t10010 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10012 = (N.T-t10012 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10020 = (N.T-t10020 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10021 = (N.T-t10021 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01001 = (N.T-t01001 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01002 = (N.T-t01002 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01010 = (N.T-t01010 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01012 = (N.T-t01012 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01020 = (N.T-t01020 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01021 = (N.T-t01021 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11001 = (N.T-t11001 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11002 = (N.T-t11002 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11010 = (N.T-t11010 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11012 = (N.T-t11012 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11020 = (N.T-t11020 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11021 = (N.T-t11021 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00101 = (N.T-t00101 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00102 = (N.T-t00102 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00110 = (N.T-t00110 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00112 = (N.T-t00112 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00120 = (N.T-t00120 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t00121 = (N.T-t00121 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10101 = (N.T-t10101 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10102 = (N.T-t10102 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10110 = (N.T-t10110 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10112 = (N.T-t10112 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10120 = (N.T-t10120 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t10121 = (N.T-t10121 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01110 = (N.T-t01110 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01112 = (N.T-t01112 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01120 = (N.T-t01120 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t01121 = (N.T-t01121 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11110 = (N.T-t11110 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11112 = (N.T-t11112 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11120 = (N.T-t11120 , refl , refl , refl) , refl , refl , refl
  triangle-image Q.F-t11121 = (N.T-t11121 , refl , refl , refl) , refl , refl , refl

include-triangle : Q.Triangle → Sub.Triangles
include-triangle x = triangle-image x .fst

private
  decode-triangle : (x : Sub.Triangles) → Σ[ a ∈ Q.Triangle ] (fst (include-triangle a) ≡ fst x)
  decode-triangle (N.T-t00002 , h) = Q.F-t00002 , refl
  decode-triangle (N.T-t00010 , h) = Q.F-t00010 , refl
  decode-triangle (N.T-t00012 , h) = Q.F-t00012 , refl
  decode-triangle (N.T-t00020 , h) = Q.F-t00020 , refl
  decode-triangle (N.T-t00021 , h) = Q.F-t00021 , refl
  decode-triangle (N.T-t10001 , h) = Q.F-t10001 , refl
  decode-triangle (N.T-t10002 , h) = Q.F-t10002 , refl
  decode-triangle (N.T-t10010 , h) = Q.F-t10010 , refl
  decode-triangle (N.T-t10012 , h) = Q.F-t10012 , refl
  decode-triangle (N.T-t10020 , h) = Q.F-t10020 , refl
  decode-triangle (N.T-t10021 , h) = Q.F-t10021 , refl
  decode-triangle (N.T-t01001 , h) = Q.F-t01001 , refl
  decode-triangle (N.T-t01002 , h) = Q.F-t01002 , refl
  decode-triangle (N.T-t01010 , h) = Q.F-t01010 , refl
  decode-triangle (N.T-t01012 , h) = Q.F-t01012 , refl
  decode-triangle (N.T-t01020 , h) = Q.F-t01020 , refl
  decode-triangle (N.T-t01021 , h) = Q.F-t01021 , refl
  decode-triangle (N.T-t11001 , h) = Q.F-t11001 , refl
  decode-triangle (N.T-t11002 , h) = Q.F-t11002 , refl
  decode-triangle (N.T-t11010 , h) = Q.F-t11010 , refl
  decode-triangle (N.T-t11012 , h) = Q.F-t11012 , refl
  decode-triangle (N.T-t11020 , h) = Q.F-t11020 , refl
  decode-triangle (N.T-t11021 , h) = Q.F-t11021 , refl
  decode-triangle (N.T-t00101 , h) = Q.F-t00101 , refl
  decode-triangle (N.T-t00102 , h) = Q.F-t00102 , refl
  decode-triangle (N.T-t00110 , h) = Q.F-t00110 , refl
  decode-triangle (N.T-t00112 , h) = Q.F-t00112 , refl
  decode-triangle (N.T-t00120 , h) = Q.F-t00120 , refl
  decode-triangle (N.T-t00121 , h) = Q.F-t00121 , refl
  decode-triangle (N.T-t10101 , h) = Q.F-t10101 , refl
  decode-triangle (N.T-t10102 , h) = Q.F-t10102 , refl
  decode-triangle (N.T-t10110 , h) = Q.F-t10110 , refl
  decode-triangle (N.T-t10112 , h) = Q.F-t10112 , refl
  decode-triangle (N.T-t10120 , h) = Q.F-t10120 , refl
  decode-triangle (N.T-t10121 , h) = Q.F-t10121 , refl
  decode-triangle (N.T-t01101 , h) = Empty.rec (false≢true (fst (snd h)))
  decode-triangle (N.T-t01102 , h) = Empty.rec (false≢true (fst (snd h)))
  decode-triangle (N.T-t01110 , h) = Q.F-t01110 , refl
  decode-triangle (N.T-t01112 , h) = Q.F-t01112 , refl
  decode-triangle (N.T-t01120 , h) = Q.F-t01120 , refl
  decode-triangle (N.T-t01121 , h) = Q.F-t01121 , refl
  decode-triangle (N.T-t11101 , h) = Empty.rec (false≢true (fst (snd h)))
  decode-triangle (N.T-t11102 , h) = Empty.rec (false≢true (fst (snd h)))
  decode-triangle (N.T-t11110 , h) = Q.F-t11110 , refl
  decode-triangle (N.T-t11112 , h) = Q.F-t11112 , refl
  decode-triangle (N.T-t11120 , h) = Q.F-t11120 , refl
  decode-triangle (N.T-t11121 , h) = Q.F-t11121 , refl
  decode-triangle (N.T-t00001 , h) = Q.F-t00001 , refl

recover-triangle : Sub.Triangles → Q.Triangle
recover-triangle x = decode-triangle x .fst

triangle-section : (x : Sub.Triangles) → include-triangle (recover-triangle x) ≡ x
triangle-section x = Σ≡Prop Sub.triangle-prop (decode-triangle x .snd)

triangle-retraction : (x : Q.Triangle) → recover-triangle (include-triangle x) ≡ x
triangle-retraction Q.F-t00001 = refl
triangle-retraction Q.F-t00002 = refl
triangle-retraction Q.F-t00010 = refl
triangle-retraction Q.F-t00012 = refl
triangle-retraction Q.F-t00020 = refl
triangle-retraction Q.F-t00021 = refl
triangle-retraction Q.F-t10001 = refl
triangle-retraction Q.F-t10002 = refl
triangle-retraction Q.F-t10010 = refl
triangle-retraction Q.F-t10012 = refl
triangle-retraction Q.F-t10020 = refl
triangle-retraction Q.F-t10021 = refl
triangle-retraction Q.F-t01001 = refl
triangle-retraction Q.F-t01002 = refl
triangle-retraction Q.F-t01010 = refl
triangle-retraction Q.F-t01012 = refl
triangle-retraction Q.F-t01020 = refl
triangle-retraction Q.F-t01021 = refl
triangle-retraction Q.F-t11001 = refl
triangle-retraction Q.F-t11002 = refl
triangle-retraction Q.F-t11010 = refl
triangle-retraction Q.F-t11012 = refl
triangle-retraction Q.F-t11020 = refl
triangle-retraction Q.F-t11021 = refl
triangle-retraction Q.F-t00101 = refl
triangle-retraction Q.F-t00102 = refl
triangle-retraction Q.F-t00110 = refl
triangle-retraction Q.F-t00112 = refl
triangle-retraction Q.F-t00120 = refl
triangle-retraction Q.F-t00121 = refl
triangle-retraction Q.F-t10101 = refl
triangle-retraction Q.F-t10102 = refl
triangle-retraction Q.F-t10110 = refl
triangle-retraction Q.F-t10112 = refl
triangle-retraction Q.F-t10120 = refl
triangle-retraction Q.F-t10121 = refl
triangle-retraction Q.F-t01110 = refl
triangle-retraction Q.F-t01112 = refl
triangle-retraction Q.F-t01120 = refl
triangle-retraction Q.F-t01121 = refl
triangle-retraction Q.F-t11110 = refl
triangle-retraction Q.F-t11112 = refl
triangle-retraction Q.F-t11120 = refl
triangle-retraction Q.F-t11121 = refl

triangle-equiv : Q.Triangle ≃ Sub.Triangles
triangle-equiv = isoToEquiv (iso include-triangle recover-triangle triangle-section triangle-retraction)

relabelling : P.Relabelling Q.presentation Sub.presentation
P.Relabelling.vertices relabelling = vertex-equiv
P.Relabelling.edges relabelling = edge-equiv
P.Relabelling.triangles relabelling = triangle-equiv
P.Relabelling.source-natural relabelling e = Σ≡Prop Sub.present-prop (edge-image e .snd .fst)
P.Relabelling.target-natural relabelling e = Σ≡Prop Sub.present-prop (edge-image e .snd .snd)
P.Relabelling.first-natural relabelling t = Σ≡Prop Sub.edge-prop (triangle-image t .snd .fst)
P.Relabelling.last-natural relabelling t = Σ≡Prop Sub.edge-prop (triangle-image t .snd .snd .fst)
P.Relabelling.long-natural relabelling t = Σ≡Prop Sub.edge-prop (triangle-image t .snd .snd .snd)

set-vertices : isSet Q.Vertex
set-vertices = isOfHLevelRespectEquiv 2 (invEquiv vertex-equiv)
  (isSetΣ N.set-vertices λ v → isProp→isSet (Sub.present-prop v))

cap-subcomplex-equiv : Q.Cap ≃ Sub.Realization
cap-subcomplex-equiv = P.relabel-realization relabelling set-vertices

closed-cap-contractible : isContr Sub.Realization
closed-cap-contractible = isOfHLevelRespectEquiv 0 cap-subcomplex-equiv cap-contractible
