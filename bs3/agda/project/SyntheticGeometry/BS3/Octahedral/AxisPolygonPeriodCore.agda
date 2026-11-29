{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriodCore where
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

import SyntheticGeometry.BS3.Octahedral.AxisPolygonVertices as V

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open V.Marked U i s public

  abstract
    flip-bit : (z : Dart) → flag-bit (flip-dart z) ≡ flag-bit z
    flip-bit (u , j) = Flip.orientation-flips-two U (fst s) (fst j) (fst (bar j)) (u j) (u (bar j))

  lift-corner : (z : Dart) → flag-bit z ≡ true → chosen (corner-of z) ≡ z
  lift-corner z h = cong Directed.outgoing (sym (cong (Directed.choose z) h))
    ∙ Directed.outgoing-origin z
  lift-side : (z : Dart) → flag-bit z ≡ false → Directed.outgoing (inr (fst z)) ≡ z
  lift-side z h = cong Directed.outgoing (sym (cong (Directed.choose z) h))
    ∙ Directed.outgoing-origin z

