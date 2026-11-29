{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolygonVertices where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; isSetBool; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; map)
open import Cubical.Relation.Nullary using (isProp¬; Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.AxisPolygonOrientation as A
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as Finite
import SyntheticGeometry.BS3.Octahedral.AxisPeriodFinite as F
import SyntheticGeometry.BS3.Octahedral.PolygonOrientationFinite as OF
import SyntheticGeometry.BS3.Octahedral.SignReflection as Flip
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignCoordinates
open import SyntheticGeometry.BS3.Octahedral.Action using (Vertex; antipode)
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (isSetFin; eq-fin)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open A.Marked U i s public
  chosen : Corner → Dart
  chosen x = Directed.outgoing (inl x)
  forward : Corner → Side
  forward x = fst (chosen x)
  finish : Side → Corner
  finish u = corner-of (Directed.outgoing (inr u))
  advance : Corner → Corner
  advance x = finish (forward x)
  vertex : Corner → Vertices U
  vertex x = fst (snd x)
  axes-set : isSet (Axes U)
  axes-set = Discrete→isSet (shape-discrete (torsor-shape U))

  vertex-injective : {v w : Corner} → vertex v ≡ vertex w → v ≡ w
  vertex-injective {v = (j , a)} {w = (k , b)} h = ΣPathP (j-path , λ t → h t , square t)
    where
    axis-path : fst j ≡ fst k
    axis-path = sym (snd a) ∙ cong (forget-sign U) h ∙ snd b
    j-path : j ≡ k
    j-path = Σ≡Prop (λ _ → isProp¬ _) axis-path
    square : PathP (λ t → forget-sign U (h t) ≡ fst (j-path t)) (snd a) (snd b)
    square = isProp→PathP (λ t → axes-set _ _) _ _

  flip-corner : Corner → Corner
  flip-corner (j , a) = j , Flip.flip U (fst j) a
  flip-side : Side → Side
  flip-side u j = Flip.flip U (fst j) (u j)
  flip-dart : Dart → Dart
  flip-dart (u , j) = flip-side u , j

