{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisEquatorCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr; isSet⊎)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (neq₁₀; neq₂₀)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.BS3.Octahedral.AxisColor as AC
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.MarkedShapeInduction

module Model (A : Type) (L : A → Type) (i : A) where

  Corner : Type
  Corner = Σ[ j ∈ S.OtherAxis A i ] L (fst j)
  Side : Type
  Side = (j : S.OtherAxis A i) → L (fst j)
  Dart : Type
  Dart = Side × S.OtherAxis A i
  Node : Type
  Node = Corner ⊎ Side
  source target : Dart → Node
  source (u , j) = inl (j , u j)
  target (u , j) = inr u
  Polygon : Type
  Polygon = G.Graph Node Dart source target

module Raw (A : Type) (L : A → Type) (i : A) (decide : Discrete A) where
  open Model A L i public
  module Color = AC.Coloring A L decide i
  module Flags = F.Signed A L

  ZeroNodes : Type
  ZeroNodes = Σ[ v ∈ S.Incidence.Vertex A L ] (Color.color v ≡ inr tt)
  ZeroEdges : Type
  ZeroEdges = Σ[ e ∈ Flags.Edges ]
    ((Color.color (Flags.source e) ≡ inr tt) × (Color.color (Flags.target e) ≡ inr tt))

  on-corner : (j : S.OtherAxis A i) (s : L (fst j)) → Color.color (inl (fst j , s)) ≡ inr tt
  on-corner (j , n) s with decide j i
  ... | yes p = Empty.rec (n p)
  ... | no _ = refl

  on-side : (u : Side) → Color.color (inr (inl (i , u))) ≡ inr tt
  on-side u with decide i i
  ... | yes _ = refl
  ... | no n = Empty.rec (n refl)

  node : Node → ZeroNodes
  node (inl ((j , n) , s)) = inl (j , s) , on-corner (j , n) s
  node (inr u) = inr (inl (i , u)) , on-side u

  dart : Dart → ZeroEdges
  dart (u , j) = inl ((i , u) , j) , on-corner j (u j) , on-side u

module Standard = Raw S.Axis (λ _ → Bool) S.x₀ axis-discrete

color-set : isSet (Bool ⊎ Unit)
color-set = isSet⊎ isSetBool isSetUnit

standard-node-inverse : Standard.ZeroNodes → Standard.Node
standard-node-inverse (inl (S.x₀ , b) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-inverse (inl (S.x₁ , b) , p) = inl ((S.x₁ , neq₁₀) , b)
standard-node-inverse (inl (S.x₂ , b) , p) = inl ((S.x₂ , neq₂₀) , b)
standard-node-inverse (inr (inl (S.x₀ , u)) , p) = inr u
standard-node-inverse (inr (inl (S.x₁ , u)) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-inverse (inr (inl (S.x₂ , u)) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-inverse (inr (inr f) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)

standard-node-section : (v : Standard.ZeroNodes) → Standard.node (standard-node-inverse v) ≡ v
standard-node-section (inl (S.x₀ , b) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-section (inl (S.x₁ , b) , p) = Σ≡Prop (λ v → color-set _ _) refl
standard-node-section (inl (S.x₂ , b) , p) = Σ≡Prop (λ v → color-set _ _) refl
standard-node-section (inr (inl (S.x₀ , u)) , p) = Σ≡Prop (λ v → color-set _ _) refl
standard-node-section (inr (inl (S.x₁ , u)) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-section (inr (inl (S.x₂ , u)) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)
standard-node-section (inr (inr f) , p) = Empty.rec (Sum.⊎Path.inl≢inr _ tt p)

standard-node-retraction : (v : Standard.Node) → standard-node-inverse (Standard.node v) ≡ v
standard-node-retraction (inl ((S.x₀ , n) , b)) = Empty.rec (n refl)
standard-node-retraction (inl ((S.x₁ , n) , b)) i = inl ((S.x₁ , isProp¬ _ neq₁₀ n i) , b)
standard-node-retraction (inl ((S.x₂ , n) , b)) i = inl ((S.x₂ , isProp¬ _ neq₂₀ n i) , b)
standard-node-retraction (inr u) = refl

standard-dart-inverse : Standard.ZeroEdges → Standard.Dart
standard-dart-inverse (inl ((S.x₀ , u) , j) , p , q) = u , j
standard-dart-inverse (inl ((S.x₁ , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-inverse (inl ((S.x₂ , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-inverse (inr (inl (f , m)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-inverse (inr (inr (f , j)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)

standard-dart-section : (d : Standard.ZeroEdges) → Standard.dart (standard-dart-inverse d) ≡ d
standard-dart-section (inl ((S.x₀ , u) , j) , p , q) =
  Σ≡Prop (λ e → isProp× (color-set _ _) (color-set _ _)) refl
standard-dart-section (inl ((S.x₁ , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-section (inl ((S.x₂ , u) , j) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-section (inr (inl (f , m)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)
standard-dart-section (inr (inr (f , j)) , p , q) = Empty.rec (Sum.⊎Path.inl≢inr _ tt q)

standard-dart-retraction : (d : Standard.Dart) → standard-dart-inverse (Standard.dart d) ≡ d
standard-dart-retraction d = refl

CellProperty : (A : Type) → (A → Type) → A → Type
CellProperty A L i = (d : Discrete A) → isEquiv (Raw.node A L i d) × isEquiv (Raw.dart A L i d)

abstract
  standard-cells : CellProperty S.Axis (λ _ → Bool) S.x₀
  standard-cells d = subst (λ d → isEquiv (Raw.node S.Axis (λ _ → Bool) S.x₀ d)
      × isEquiv (Raw.dart S.Axis (λ _ → Bool) S.x₀ d)) (isPropDiscrete axis-discrete d)
    (snd (isoToEquiv (iso Standard.node standard-node-inverse standard-node-section standard-node-retraction)) ,
     snd (isoToEquiv (iso Standard.dart standard-dart-inverse standard-dart-section standard-dart-retraction)))

module Normalize = Marked CellProperty standard-cells

cells : {A : Type} (L : A → Type) → PT.∥ A ≃ S.Axis ∥₁
  → ((j : A) → PT.∥ L j ≃ Bool ∥₁) → (i : A) → CellProperty A L i
cells = Normalize.merely (λ A L i → isPropΠ λ d → isProp× (isPropIsEquiv _) (isPropIsEquiv _))
