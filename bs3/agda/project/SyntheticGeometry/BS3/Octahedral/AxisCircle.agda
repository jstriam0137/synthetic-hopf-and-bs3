{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.AxisCircle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.SubdividedJoin as J
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as C
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
open import SyntheticGeometry.BS3.Octahedral.MarkedShapeInduction
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Model = C.Model S.Axis (λ _ → Bool) S.x₀

node-to : Model.Node → J.Four.Node
node-to (inl ((S.x₀ , n) , b)) = Empty.rec (n refl)
node-to (inl ((S.x₁ , n) , b)) = inl (inl b)
node-to (inl ((S.x₂ , n) , b)) = inl (inr b)
node-to (inr u) = inr (u (other S.x₀ false) , u (other S.x₀ true))

node-from : J.Four.Node → Model.Node
node-from (inl (inl a)) = inl ((S.x₁ , neq₁₀) , a)
node-from (inl (inr b)) = inl ((S.x₂ , neq₂₀) , b)
node-from (inr (a , b)) = inr (edge-signs S.x₀ a b)

node-section : (v : J.Four.Node) → node-to (node-from v) ≡ v
node-section (inl (inl a)) = refl
node-section (inl (inr b)) = refl
node-section (inr (a , b)) = refl
node-retraction : (v : Model.Node) → node-from (node-to v) ≡ v
node-retraction (inl ((S.x₀ , n) , b)) = Empty.rec (n refl)
node-retraction (inl ((S.x₁ , n) , b)) i = inl ((S.x₁ , isProp¬ _ neq₁₀ n i) , b)
node-retraction (inl ((S.x₂ , n) , b)) i = inl ((S.x₂ , isProp¬ _ neq₂₀ n i) , b)
node-retraction (inr u) i = inr (edge-eta S.x₀ u i)

dart-to : Model.Dart → J.Four.Dart
dart-to (u , j) = (u (other S.x₀ false) , u (other S.x₀ true)) , other-index S.x₀ j
dart-from : J.Four.Dart → Model.Dart
dart-from ((a , b) , s) = edge-signs S.x₀ a b , other S.x₀ s
dart-section : (d : J.Four.Dart) → dart-to (dart-from d) ≡ d
dart-section ((a , b) , false) = refl
dart-section ((a , b) , true) = refl
dart-retraction : (d : Model.Dart) → dart-from (dart-to d) ≡ d
dart-retraction (u , j) i = edge-eta S.x₀ u i , other-retraction S.x₀ j i

diagram : R.Diagram ℓ-zero
R.Vertices diagram = Model.Node
R.Edges diagram = Model.Dart
R.source diagram = Model.source
R.target diagram = Model.target

source-natural : (d : Model.Dart) → node-to (Model.source d) ≡ J.Four.source (dart-to d)
source-natural (u , (S.x₀ , n)) = Empty.rec (n refl)
source-natural (u , (S.x₁ , n)) i = inl (inl (u (S.x₁ , isProp¬ _ n neq₁₀ i)))
source-natural (u , (S.x₂ , n)) i = inl (inr (u (S.x₂ , isProp¬ _ n neq₂₀ i)))

module Relabel = R.Relabel diagram J.Four.diagram
  (isoToEquiv (iso node-to node-from node-section node-retraction))
  (isoToEquiv (iso dart-to dart-from dart-section dart-retraction))
  source-natural (λ _ → refl)

standard-circle : Model.Polygon ≃ Circle.S¹
standard-circle = compEquiv Relabel.equivalence J.four-circle

CircleProperty : (A : Type) → (A → Type) → A → Type
CircleProperty A L i = PT.∥ C.Model.Polygon A L i ≃ Circle.S¹ ∥₁
module Normalize = Marked CircleProperty PT.∣ standard-circle ∣₁

polygon-circles : {A : Type} (L : A → Type) → PT.∥ A ≃ S.Axis ∥₁
  → ((j : A) → PT.∥ L j ≃ Bool ∥₁) → (i : A) → CircleProperty A L i
polygon-circles = Normalize.merely (λ _ _ _ → PT.squash₁)

axis-circles : (U : Base) (i : Axes U) → PT.∥ AP.axis-equator U i ≃ Circle.S¹ ∥₁
axis-circles U i = PT.map (λ e → compEquiv (invEquiv (E.axis-subdivision U i)) e)
  (polygon-circles (Signs U) (torsor-shape U) (signs-locally U) i)
