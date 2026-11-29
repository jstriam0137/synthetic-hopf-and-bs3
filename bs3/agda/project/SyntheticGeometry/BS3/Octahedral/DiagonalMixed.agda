{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalMixed where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt; isSetUnit)
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorCells as E
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision

module Model (A Side : Type) (L : A → Type) (side-of : (j : A) → L j → Side) where
  edge-constant : (u : S.Incidence.Edge A L) → Type
  edge-constant (m , u) = Σ[ s ∈ Side ] ((j : S.OtherAxis A m) → side-of (fst j) (u j) ≡ s)
  face-constant : ((j : A) → L j) → Type
  face-constant f = Σ[ s ∈ Side ] ((j : A) → side-of j (f j) ≡ s)
  Corner : Type
  Corner = Σ[ u ∈ S.Incidence.Edge A L ] (¬ edge-constant u)
  Face : Type
  Face = Σ[ f ∈ ((j : A) → L j) ] (¬ face-constant f)
  Dart : Type
  Dart = Σ[ fm ∈ (((j : A) → L j) × A) ]
    ((¬ edge-constant (snd fm , λ j → fst fm (fst j))) × (¬ face-constant (fst fm)))
  corner : Dart → Corner
  corner ((f , m) , p , q) = (m , (λ j → f (fst j))) , p
  face : Dart → Face
  face ((f , m) , p , q) = f , q
  abstract
    incidence-unique : (x y : Dart) → corner x ≡ corner y → face x ≡ face y → x ≡ y
    incidence-unique x y p q = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _))
      (cong₂ (λ (f : (j : A) → L j) (m : A) → f , m)
        (cong fst q) (cong (λ c → fst (fst c)) p))
  Node : Type
  Node = Corner ⊎ Face
  source target : Dart → Node
  source ((f , m) , p , q) = inl ((m , (λ j → f (fst j))) , p)
  target ((f , m) , p , q) = inr (f , q)
  diagram : R.Diagram ℓ-zero
  R.Vertices diagram = Node
  R.Edges diagram = Dart
  R.source diagram = source
  R.target diagram = target
  Polygon : Type
  Polygon = R.Realization diagram

module Compare (A Side : Type) (L : A → Type)
  (fi : Counted A) (inh : PT.∥ A ∥₁)
  (fo : (m : A) → Counted (S.OtherAxis A m))
  (io : (m : A) → PT.∥ S.OtherAxis A m ∥₁)
  (decide : Discrete Side) (side-of : (j : A) → L j → Side) where
  module Raw = E.Raw A Side L fi inh fo io decide side-of
  module Mixed = Model A Side L side-of
  color-set = Sum.isSet⊎ (Discrete→isSet decide) isSetUnit

  node-to : Raw.Node → Mixed.Node
  node-to (inl ((m , u) , p)) = inl ((m , u) , Raw.Color.Edge.mixed-out m u p)
  node-to (inr (f , p)) = inr (f , Raw.Color.Face.mixed-out f p)
  node-from : Mixed.Node → Raw.Node
  node-from (inl ((m , u) , p)) = inl ((m , u) , Raw.Color.Edge.mixed-in m u p)
  node-from (inr (f , p)) = inr (f , Raw.Color.Face.mixed-in f p)
  node-section : (v : Mixed.Node) → node-to (node-from v) ≡ v
  node-section (inl (u , p)) = cong inl (Σ≡Prop (λ _ → isProp¬ _) refl)
  node-section (inr (f , p)) = cong inr (Σ≡Prop (λ _ → isProp¬ _) refl)
  node-retraction : (v : Raw.Node) → node-from (node-to v) ≡ v
  node-retraction (inl (u , p)) = cong inl (Σ≡Prop (λ _ → color-set _ _) refl)
  node-retraction (inr (f , p)) = cong inr (Σ≡Prop (λ _ → color-set _ _) refl)

  dart-to : Raw.Dart → Mixed.Dart
  dart-to ((f , m) , p , q) = (f , m) , Raw.Color.Edge.mixed-out m (λ j → f (fst j)) p , Raw.Color.Face.mixed-out f q
  dart-from : Mixed.Dart → Raw.Dart
  dart-from ((f , m) , p , q) = (f , m) , Raw.Color.Edge.mixed-in m (λ j → f (fst j)) p , Raw.Color.Face.mixed-in f q
  dart-section : (d : Mixed.Dart) → dart-to (dart-from d) ≡ d
  dart-section d = Σ≡Prop (λ _ → isProp× (isProp¬ _) (isProp¬ _)) refl
  dart-retraction : (d : Raw.Dart) → dart-from (dart-to d) ≡ d
  dart-retraction d = Σ≡Prop (λ _ → isProp× (color-set _ _) (color-set _ _)) refl

  module Relabel = R.Relabel Raw.diagram Mixed.diagram
    (isoToEquiv (iso node-to node-from node-section node-retraction))
    (isoToEquiv (iso dart-to dart-from dart-section dart-retraction))
    (λ { ((f , m) , p , q) → refl }) (λ { ((f , m) , p , q) → refl })

  abstract
    equivalence : Raw.Polygon ≃ Mixed.Polygon
    equivalence = Relabel.equivalence

    equivalence-readback : (x : Raw.Polygon) → equivalence .fst x ≡ Relabel.equivalence .fst x
    equivalence-readback x = refl
