{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormalFinite where

-- The original cross-product normal and shared-axis formulas, verified
-- against the literal 24-element rotation action.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.Orbits
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals using (choose; oriented-eqb; oriented-eqb-sound)

cycle : Axis → Axis
cycle i = fst (third-turn (i , true))

component : Diagonal → Axis → Axis → Vertex
component d i j = j , (if eq-fin 3 j (cycle i)
  then not (bool-eqb (positive d i) (positive d (cycle j)))
  else bool-eqb (positive d i) (positive d (cycle i)))

on-face : Diagonal → Vertex → Axis → Vertex
on-face d v j = j , bool-eqb (bool-eqb (snd v) (positive d (fst v))) (positive d j)

plus-axis : Diagonal → Vertex → Axis
plus-axis d v = if vertex-eqb (on-face d v (cycle (fst v)))
    (component d (fst v) (cycle (fst v)))
  then cycle (fst v) else cycle (cycle (fst v))

private
  skip-equal : (i j : Axis) (test : Bool) → ¬ (j ≡ i)
    → (if eq-fin 3 j i then true else test) ≡ true → test ≡ true
  skip-equal i j test apart p with eq-fin 3 j i | eq-fin-sound 3 j i
  ... | true | sound = Empty.rec (apart (sound refl))
  ... | false | sound = p

abstract
  component-test : (r : Rotation) (d : Diagonal) (i j : Axis)
    → (if eq-fin 3 j i then true else vertex-eqb
        (component (diagonal-act r d) (act-axis r i) (act-axis r j))
        (act r (component d i j))) ≡ true
  component-test r d i j = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion diagonal-exhaustion
      (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3))))
    bool-eqb bool-eqb-sound
    (λ { (r , d , i , j) → if eq-fin 3 j i then true else vertex-eqb
      (component (diagonal-act r d) (act-axis r i) (act-axis r j))
      (act r (component d i j)) }) (λ _ → true) refl (r , d , i , j)

  component-equivariant : (r : Rotation) (d : Diagonal) (i j : Axis) → ¬ (j ≡ i)
    → component (diagonal-act r d) (act-axis r i) (act-axis r j) ≡ act r (component d i j)
  component-equivariant r d i j apart = vertex-eqb-sound _ _
    (skip-equal i j _ apart (component-test r d i j))

  face-equivariant : (r : Rotation) (d : Diagonal) (v : Vertex) (j : Axis)
    → on-face (diagonal-act r d) (act r v) (act-axis r j) ≡ act r (on-face d v j)
  face-equivariant r d v j = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion diagonal-exhaustion
      (product-exhaustion vertex-exhaustion (fin-exhaustion 3))))
    vertex-eqb vertex-eqb-sound
    (λ { (r , d , v , j) → on-face (diagonal-act r d) (act r v) (act-axis r j) })
    (λ { (r , d , v , j) → act r (on-face d v j) }) refl (r , d , v , j)

  face-roundtrip : (d : Diagonal) (v : Vertex) (j : Axis)
    → on-face d (on-face d v j) (fst v) ≡ v
  face-roundtrip d v j = check-equality
    (product-exhaustion diagonal-exhaustion (product-exhaustion vertex-exhaustion (fin-exhaustion 3)))
    vertex-eqb vertex-eqb-sound (λ { (d , v , j) → on-face d (on-face d v j) (fst v) })
    (λ { (d , v , j) → v }) refl (d , v , j)

  plus-equivariant : (r : Rotation) (d : Diagonal) (v : Vertex)
    → plus-axis (diagonal-act r d) (act r v) ≡ act-axis r (plus-axis d v)
  plus-equivariant r d v = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion diagonal-exhaustion vertex-exhaustion))
    (eq-fin 3) (eq-fin-sound 3)
    (λ { (r , d , v) → plus-axis (diagonal-act r d) (act r v) })
    (λ { (r , d , v) → act-axis r (plus-axis d v) }) refl (r , d , v)

  plus-other : (d : Diagonal) (v : Vertex) → eq-fin 3 (plus-axis d v) (fst v) ≡ false
  plus-other d v = check-equality (product-exhaustion diagonal-exhaustion vertex-exhaustion)
    bool-eqb bool-eqb-sound (λ { (d , v) → eq-fin 3 (plus-axis d v) (fst v) })
    (λ _ → false) refl (d , v)

  normal-at-plus : (d : Diagonal) (v : Vertex)
    → on-face d (component d (fst v) (plus-axis d v)) (fst v) ≡ v
  normal-at-plus d v = check-equality (product-exhaustion diagonal-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound
    (λ { (d , v) → on-face d (component d (fst v) (plus-axis d v)) (fst v) }) snd refl (d , v)

  plus-at-normal-test : (d : Diagonal) (i j : Axis)
    → (if eq-fin 3 j i then true else eq-fin 3 (plus-axis d (on-face d (component d i j) i)) j) ≡ true
  plus-at-normal-test d i j = check-equality
    (product-exhaustion diagonal-exhaustion (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3)))
    bool-eqb bool-eqb-sound
    (λ { (d , i , j) → if eq-fin 3 j i then true else eq-fin 3 (plus-axis d (on-face d (component d i j) i)) j })
    (λ _ → true) refl (d , i , j)

  plus-at-normal : (d : Diagonal) (i j : Axis) → ¬ (j ≡ i)
    → plus-axis d (on-face d (component d i j) i) ≡ j
  plus-at-normal d i j apart = eq-fin-sound 3 _ _
    (skip-equal i j _ apart (plus-at-normal-test d i j))


abstract
  choose-face : (d : Diagonal) (v : Vertex) (j : Axis)
    → choose d (on-face d v j) ≡ choose d v
  choose-face d v j = check-equality
    (product-exhaustion diagonal-exhaustion (product-exhaustion vertex-exhaustion (fin-exhaustion 3)))
    oriented-eqb oriented-eqb-sound (λ { (d , v , j) → choose d (on-face d v j) })
    (λ { (d , v , j) → choose d v }) refl (d , v , j)
