{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; not; if_then_else_; _or_)
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.Orbits using (positive)
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals

square-positive : Axis → Vertex → Vertex
square-positive i v with toℕ i
... | zero = third-turn (quarter-turn (third-turn (third-turn v)))
... | suc zero = third-turn (third-turn (quarter-turn (third-turn v)))
... | suc (suc _) = quarter-turn v

square-next : Vertex → Vertex → Vertex
square-next (i , true) v = square-positive i v
square-next (i , false) v = square-positive i (square-positive i (square-positive i v))

diagonal-sign : Oriented → Axis → Bool
diagonal-sign (d , s) i = bool-eqb s (positive d i)
diagonal-matrix : Oriented → Vertex → Vertex
diagonal-matrix p (i , b) = i , bool-eqb b (diagonal-sign p i)
determinant : Oriented → Bool
determinant p = bool-eqb (diagonal-sign p x-axis)
  (bool-eqb (diagonal-sign p y-axis) (diagonal-sign p z-axis))
hex-next : Oriented → Vertex → Vertex
hex-next p v = antipode (diagonal-matrix p
  (if determinant p then third-turn (diagonal-matrix p v)
   else third-turn (third-turn (diagonal-matrix p v))))
opposite : Oriented → Oriented
opposite (d , s) = d , not s

third : Axis → Axis → Axis
third i j = if eq-fin 3 i j then i else
  if (eq-fin 3 i x-axis or eq-fin 3 j x-axis) then
    (if (eq-fin 3 i y-axis or eq-fin 3 j y-axis) then z-axis else y-axis)
  else x-axis

hex-axis : Oriented → Axis → Axis
hex-axis p j = fst (hex-next p (j , true))

abstract
  square-equivariant : (r : Rotation) (p v : Vertex)
    → square-next (act r p) (act r v) ≡ act r (square-next p v)
  square-equivariant r p v = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion vertex-exhaustion vertex-exhaustion))
    vertex-eqb vertex-eqb-sound
    (λ { (r , p , v) → square-next (act r p) (act r v) })
    (λ { (r , p , v) → act r (square-next p v) }) refl (r , p , v)

  square-reverse : (p v : Vertex) → square-next (antipode p) (square-next p v) ≡ v
  square-reverse p v = check-equality (product-exhaustion vertex-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound
    (λ { (p , v) → square-next (antipode p) (square-next p v) }) snd refl (p , v)

  square-twice-test : (p v : Vertex) → square-next p (square-next p v)
    ≡ (if eq-fin 3 (fst p) (fst v) then v else antipode v)
  square-twice-test p v = check-equality (product-exhaustion vertex-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound
    (λ { (p , v) → square-next p (square-next p v) })
    (λ { (p , v) → if eq-fin 3 (fst p) (fst v) then v else antipode v }) refl (p , v)

  hex-equivariant : (r : Rotation) (p : Oriented) (v : Vertex)
    → hex-next (oriented-act r p) (act r v) ≡ act r (hex-next p v)
  hex-equivariant r p v = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion oriented-exhaustion vertex-exhaustion))
    vertex-eqb vertex-eqb-sound
    (λ { (r , p , v) → hex-next (oriented-act r p) (act r v) })
    (λ { (r , p , v) → act r (hex-next p v) }) refl (r , p , v)

  hex-reverse : (p : Oriented) (v : Vertex) → hex-next (opposite p) (hex-next p v) ≡ v
  hex-reverse p v = check-equality (product-exhaustion oriented-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound (λ { (p , v) → hex-next (opposite p) (hex-next p v) }) snd refl (p , v)

  hex-thrice : (p : Oriented) (v : Vertex) → hex-next p (hex-next p (hex-next p v)) ≡ antipode v
  hex-thrice p v = check-equality (product-exhaustion oriented-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound (λ { (p , v) → hex-next p (hex-next p (hex-next p v)) })
    (λ { (p , v) → antipode v }) refl (p , v)

  third-equivariant : (r : Rotation) (i j : Axis)
    → third (act-axis r i) (act-axis r j) ≡ act-axis r (third i j)
  third-equivariant r i j = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3)))
    (eq-fin 3) (eq-fin-sound 3)
    (λ { (r , i , j) → third (act-axis r i) (act-axis r j) })
    (λ { (r , i , j) → act-axis r (third i j) }) refl (r , i , j)

  third-square : (i j : Axis) → third i (third i j) ≡ j
  third-square i j = check-equality (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3))
    (eq-fin 3) (eq-fin-sound 3) (λ { (i , j) → third i (third i j) }) snd refl (i , j)

  third-first : (i j : Axis) → eq-fin 3 (third i j) i ≡ eq-fin 3 i j
  third-first i j = check-equality (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3))
    bool-eqb bool-eqb-sound (λ { (i , j) → eq-fin 3 (third i j) i })
    (λ { (i , j) → eq-fin 3 i j }) refl (i , j)

  third-second : (i j : Axis) → eq-fin 3 (third i j) j ≡ eq-fin 3 i j
  third-second i j = check-equality (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3))
    bool-eqb bool-eqb-sound (λ { (i , j) → eq-fin 3 (third i j) j })
    (λ { (i , j) → eq-fin 3 i j }) refl (i , j)

  third-exhaust : (i j k : Axis)
    → (eq-fin 3 i j or (eq-fin 3 k i or (eq-fin 3 k j or eq-fin 3 k (third i j)))) ≡ true
  third-exhaust i j k = check-equality
    (product-exhaustion (fin-exhaustion 3) (product-exhaustion (fin-exhaustion 3) (fin-exhaustion 3)))
    bool-eqb bool-eqb-sound
    (λ { (i , j , k) → eq-fin 3 i j or (eq-fin 3 k i or (eq-fin 3 k j or eq-fin 3 k (third i j))) })
    (λ _ → true) refl (i , j , k)

  hex-axis-equivariant : (r : Rotation) (p : Oriented) (j : Axis)
    → hex-axis (oriented-act r p) (act-axis r j) ≡ act-axis r (hex-axis p j)
  hex-axis-equivariant r p j = check-equality
    (product-exhaustion rotation-exhaustion (product-exhaustion oriented-exhaustion (fin-exhaustion 3)))
    (eq-fin 3) (eq-fin-sound 3)
    (λ { (r , p , j) → hex-axis (oriented-act r p) (act-axis r j) })
    (λ { (r , p , j) → act-axis r (hex-axis p j) }) refl (r , p , j)

  hex-axis-free : (p : Oriented) (j : Axis) → eq-fin 3 (hex-axis p j) j ≡ false
  hex-axis-free p j = check-equality (product-exhaustion oriented-exhaustion (fin-exhaustion 3))
    bool-eqb bool-eqb-sound (λ { (p , j) → eq-fin 3 (hex-axis p j) j }) (λ _ → false) refl (p , j)

  hex-axis-third : (p : Oriented) (j : Axis) → third j (hex-axis p j) ≡ hex-axis p (hex-axis p j)
  hex-axis-third p j = check-equality (product-exhaustion oriented-exhaustion (fin-exhaustion 3))
    (eq-fin 3) (eq-fin-sound 3) (λ { (p , j) → third j (hex-axis p j) })
    (λ { (p , j) → hex-axis p (hex-axis p j) }) refl (p , j)

  hex-axis-three : (p : Oriented) (j : Axis) → hex-axis p (hex-axis p (hex-axis p j)) ≡ j
  hex-axis-three p j = check-equality (product-exhaustion oriented-exhaustion (fin-exhaustion 3))
    (eq-fin 3) (eq-fin-sound 3) (λ { (p , j) → hex-axis p (hex-axis p (hex-axis p j)) }) snd refl (p , j)
