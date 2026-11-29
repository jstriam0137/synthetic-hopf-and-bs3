{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalEquatorCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DC
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision

module Raw (A Side : Type) (L : A → Type)
  (fi : Counted A) (inh : PT.∥ A ∥₁)
  (fo : (m : A) → Counted (S.OtherAxis A m))
  (io : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (side-of : (j : A) → L j → Side) where
  module Color = DC.Coloring A L Side fi inh fo io decide side-of
  module Flags = F.Signed A L

  Corner : Type
  Corner = Σ[ u ∈ S.Incidence.Edge A L ] (Color.Edge.value (fst u) (snd u) ≡ inr tt)
  Face : Type
  Face = Σ[ f ∈ ((j : A) → L j) ] (Color.Face.value f ≡ inr tt)
  Dart : Type
  Dart = Σ[ fm ∈ (((j : A) → L j) × A) ]
    ((Color.Edge.value (snd fm) (λ j → fst fm (fst j)) ≡ inr tt)
     × (Color.Face.value (fst fm) ≡ inr tt))
  Node : Type
  Node = Corner ⊎ Face
  source target : Dart → Node
  source ((f , m) , p , q) = inl ((m , (λ j → f (fst j))) , p)
  target ((f , m) , p , q) = inr (f , q)
  Polygon : Type
  Polygon = G.Graph Node Dart source target

  ZeroNodes : Type
  ZeroNodes = Σ[ v ∈ S.Incidence.Vertex A L ] (Color.color v ≡ inr tt)
  ZeroEdges : Type
  ZeroEdges = Σ[ e ∈ Flags.Edges ]
    ((Color.color (Flags.source e) ≡ inr tt) × (Color.color (Flags.target e) ≡ inr tt))

  node : Node → ZeroNodes
  node (inl (u , p)) = inr (inl u) , p
  node (inr (f , p)) = inr (inr f) , p
  node-inverse : ZeroNodes → Node
  node-inverse (inl (j , s) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  node-inverse (inr (inl u) , p) = inl (u , p)
  node-inverse (inr (inr f) , p) = inr (f , p)
  node-section : (v : ZeroNodes) → node (node-inverse v) ≡ v
  node-section (inl (j , s) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  node-section (inr (inl u) , p) = refl
  node-section (inr (inr f) , p) = refl
  node-retraction : (v : Node) → node-inverse (node v) ≡ v
  node-retraction (inl _) = refl
  node-retraction (inr _) = refl

  dart : Dart → ZeroEdges
  dart ((f , m) , p , q) = inr (inl (f , m)) , p , q
  dart-inverse : ZeroEdges → Dart
  dart-inverse (inl ((m , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  dart-inverse (inr (inl (f , m)) , p , q) = (f , m) , p , q
  dart-inverse (inr (inr (f , j)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  dart-section : (d : ZeroEdges) → dart (dart-inverse d) ≡ d
  dart-section (inl ((m , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  dart-section (inr (inl (f , m)) , p , q) = refl
  dart-section (inr (inr (f , j)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
  dart-retraction : (d : Dart) → dart-inverse (dart d) ≡ d
  dart-retraction d = refl

  node-equivalence : Node ≃ ZeroNodes
  node-equivalence = isoToEquiv (iso node node-inverse node-section node-retraction)
  dart-equivalence : Dart ≃ ZeroEdges
  dart-equivalence = isoToEquiv (iso dart dart-inverse dart-section dart-retraction)

  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target

