{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriod where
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

import SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriodCore as Core

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open Core.Marked U i s public

  abstract
    between : (u : Side) (j : Others) → flag-bit (u , j) ≡ true
      → vertex (finish u) ≡ W.square-vertex-turn U (fst s) (fst (u j))
    between u j h = cong (vertex ∘ corner-of) (lift-side (u , bar j)
        (bit-swap u j ∙ cong not h))
      ∙ Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× (isSetFin {m = 3}) isSetBool _ _)
        (funExt λ t → sym (F.positive-next (fst (fst s) t)
          (fst (fst (u j)) t) (fst (fst (u (bar j))) t)
          (W.Marked.Frame.orientation-at U (fst s) (fst (u j)) (fst (u (bar j))) t ∙ h)))

    advances : (x : Corner) → vertex (advance x) ≡ W.square-vertex-turn U (fst s) (vertex x)
    advances x = between (fst (chosen x)) (snd (chosen x)) (Directed.starts x)
      ∙ cong (W.square-vertex-turn U (fst s) ∘ vertex) (Directed.outgoing-corner x)

    corner-half-turn : (x : Corner) → advance (advance x) ≡ flip-corner x
    corner-half-turn x = vertex-injective (advances (advance x)
      ∙ cong (W.square-vertex-turn U (fst s)) (advances x)
      ∙ Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× (isSetFin {m = 3}) isSetBool _ _)
        (funExt λ t → Finite.square-twice-test (fst (fst s) t) (fst (vertex x) t)
          ∙ cong (λ b → if b then fst (vertex x) t else antipode (fst (vertex x) t))
            (OF.eq-fin-false 3 _ _ (λ p → W.Marked.axis-apart U i (fst x) t
              (sym (coordinate-axis U t s) ∙ p ∙ coordinate-axis U t (snd x))))
          ∙ sym (Flip.flip-coordinate U t (fst (fst x)) (snd x))))

    forward-flip : (x : Corner) → forward (flip-corner x) ≡ flip-side (forward x)
    forward-flip x = cong (forward ∘ flip-corner) (sym (Directed.outgoing-corner x))
      ∙ cong fst (lift-corner (flip-dart (chosen x)) (flip-bit (chosen x) ∙ Directed.starts x))

  side-origin : (u : Side) → Σ[ x ∈ Corner ] forward x ≡ u
  side-origin u = corner-of z , (cong fst (lift-corner z (cong snd beta)) ∙ cong fst beta)
    where
    z : Dart
    z = invEq Directed.side-bit (u , true)
    beta : (fst z , flag-bit z) ≡ (u , true)
    beta = secEq Directed.side-bit (u , true)

  abstract
    side-half-turn : (u : Side) → forward (finish (forward (finish u))) ≡ flip-side u
    side-half-turn u = sym (cong (λ u → forward (finish (forward (finish u)))) (snd (side-origin u)))
      ∙ cong forward (corner-half-turn (fst (side-origin u)))
      ∙ forward-flip (fst (side-origin u))
      ∙ cong flip-side (snd (side-origin u))

    square-node-half : (x : Node)
      → Directed.next (Directed.next (Directed.next (Directed.next x))) ≡ map flip-corner flip-side x
    square-node-half (inl x) = cong inl (corner-half-turn x)
    square-node-half (inr u) = cong inr (side-half-turn u)
