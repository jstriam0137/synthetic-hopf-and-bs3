{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Rotations where

-- The 24 rotations obtained by reducing the quaternionic a-exponent
-- modulo four.  Both the group and its action are actual finite models.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; _or_; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Fin as Ordinal
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group₀; makeGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as BO
open import SyntheticGeometry.BS3.Octahedral.Action

Rotation : Type₀
Rotation = Triple 3 2 4

lift-rotation : Rotation → BO.Form
lift-rotation (t , j , i) = t , j , literal 7 (toℕ i)

mod4-bounded : ℕ → ℕ
mod4-bounded (suc (suc (suc (suc n)))) = n
mod4-bounded n = n

quotient : BO.Form → Rotation
quotient (t , j , i) = t , j , literal 3 (mod4-bounded (toℕ i))

compose : Rotation → Rotation → Rotation
compose r s = quotient (BO.multiply (lift-rotation r) (lift-rotation s))

identity : Rotation
identity = quotient BO.identity

inverse : Rotation → Rotation
inverse r = quotient (BO.inverse (lift-rotation r))

rotation-eqb : Rotation → Rotation → Bool
rotation-eqb = triple-eqb {a = 3} {b = 2} {c = 4}

rotation-eqb-sound : (r s : Rotation) → rotation-eqb r s ≡ true → r ≡ s
rotation-eqb-sound = triple-eqb-sound {a = 3} {b = 2} {c = 4}

rotation-exhaustion : Exhaustion Rotation
rotation-exhaustion = triple-exhaustion 3 2 4

abstract
  quotient-section : (r : Rotation) → quotient (lift-rotation r) ≡ r
  quotient-section = check-equality rotation-exhaustion rotation-eqb rotation-eqb-sound
    (quotient ∘ lift-rotation) (idfun Rotation) refl

  quotient-compose : (g h : BO.Form)
    → quotient (BO.multiply g h) ≡ compose (quotient g) (quotient h)
  quotient-compose g h = check-equality
    (product-exhaustion form-exhaustion form-exhaustion)
    rotation-eqb rotation-eqb-sound
    (λ { (g , h) → quotient (BO.multiply g h) })
    (λ { (g , h) → compose (quotient g) (quotient h) }) refl (g , h)

-- The quotient has a section and preserves multiplication.  Its group laws
-- descend from the binary octahedral group along this section.
abstract
  associative : (r s t : Rotation) → compose r (compose s t) ≡ compose (compose r s) t
  associative r s t =
    cong (λ v → compose v (compose s t)) (sym (quotient-section r))
    ∙ sym (quotient-compose (lift-rotation r) (BO.multiply (lift-rotation s) (lift-rotation t)))
    ∙ cong quotient (BO.associative (lift-rotation r) (lift-rotation s) (lift-rotation t))
    ∙ quotient-compose (BO.multiply (lift-rotation r) (lift-rotation s)) (lift-rotation t)
    ∙ cong (compose (compose r s)) (quotient-section t)

  right-identity : (r : Rotation) → compose r identity ≡ r
  right-identity r = cong (λ v → compose v identity) (sym (quotient-section r))
    ∙ sym (quotient-compose (lift-rotation r) BO.identity)
    ∙ cong quotient (BO.right-identity (lift-rotation r)) ∙ quotient-section r

  left-identity : (r : Rotation) → compose identity r ≡ r
  left-identity r = cong (compose identity) (sym (quotient-section r))
    ∙ sym (quotient-compose BO.identity (lift-rotation r))
    ∙ cong quotient (BO.left-identity (lift-rotation r)) ∙ quotient-section r

  right-inverse : (r : Rotation) → compose r (inverse r) ≡ identity
  right-inverse r = cong (λ v → compose v (inverse r)) (sym (quotient-section r))
    ∙ sym (quotient-compose (lift-rotation r) (BO.inverse (lift-rotation r)))
    ∙ cong quotient (BO.right-inverse (lift-rotation r))

  left-inverse : (r : Rotation) → compose (inverse r) r ≡ identity
  left-inverse r = cong (compose (inverse r)) (sym (quotient-section r))
    ∙ sym (quotient-compose (BO.inverse (lift-rotation r)) (lift-rotation r))
    ∙ cong quotient (BO.left-inverse (lift-rotation r))

rotation-group : Group₀
rotation-group = makeGroup identity compose inverse
  (isSet× (isSetFin {m = 3}) (isSet× (isSetFin {m = 2}) (isSetFin {m = 4})))
  associative right-identity left-identity right-inverse left-inverse

rotation-order : Rotation ≃ Ordinal.Fin 24
rotation-order = compEquiv
  (Σ-cong-equiv (ordinal-equiv 3)
    (λ _ → compEquiv (Σ-cong-equiv (ordinal-equiv 2) (λ _ → ordinal-equiv 4))
       (Ordinal.factorEquiv {n = 2} {m = 4})))
  (Ordinal.factorEquiv {n = 3} {m = 8})

quotient-hom : GroupHom BO.binary-octahedral-group rotation-group
quotient-hom = quotient , makeIsGroupHom quotient-compose

act : Rotation → Vertex → Vertex
act r = rotate (lift-rotation r)

act-axis : Rotation → Axis → Axis
act-axis r = rotate-axis (lift-rotation r)

abstract
  factors : (g : BO.Form) (v : Vertex) → act (quotient g) v ≡ rotate g v
  factors g v = check-equality (product-exhaustion form-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound
    (λ { (g , v) → act (quotient g) v })
    (λ { (g , v) → rotate g v }) refl (g , v)

action-product : (r s : Rotation) (v : Vertex) → act (compose r s) v ≡ act r (act s v)
action-product r s v = factors (BO.multiply (lift-rotation r) (lift-rotation s)) v
  ∙ rotate-product (lift-rotation r) (lift-rotation s) v

action-projects : (r : Rotation) (v : Vertex) → fst (act r v) ≡ act-axis r (fst v)
action-projects r = rotate-projects (lift-rotation r)

action-antipode : (r : Rotation) (v : Vertex) → act r (antipode v) ≡ antipode (act r v)
action-antipode r = rotate-antipode (lift-rotation r)

rotation-vertex-equiv : Rotation → Vertex ≃ Vertex
rotation-vertex-equiv r = vertex-action-equiv (lift-rotation r)

rotation-axis-equiv : Rotation → Axis ≃ Axis
rotation-axis-equiv r = axis-action-equiv (lift-rotation r)

abstract
  faithful : (r : Rotation) → fixes-frame (lift-rotation r) ≡ rotation-eqb r identity
  faithful = check-equality rotation-exhaustion bool-eqb bool-eqb-sound
    (fixes-frame ∘ lift-rotation) (λ r → rotation-eqb r identity) refl

positive-frame : Vertex → Vertex → Vertex → Bool
positive-frame (i , s) (j , t) (k , u) =
  if (eq-fin 3 i j or (eq-fin 3 j k or eq-fin 3 i k)) then false else
    let even = eq-fin 3 j (fst (third-turn (i , true)))
        sign₁ = if s then even else not even
        sign₂ = if t then sign₁ else not sign₁
    in if u then sign₂ else not sign₂

abstract
  preserves-orientation : (r : Rotation) (v w u : Vertex)
    → positive-frame (act r v) (act r w) (act r u) ≡ positive-frame v w u
  preserves-orientation r v w u = check-equality
    (product-exhaustion rotation-exhaustion
      (product-exhaustion vertex-exhaustion
        (product-exhaustion vertex-exhaustion vertex-exhaustion)))
    bool-eqb bool-eqb-sound
    (λ { (r , v , w , u) → positive-frame (act r v) (act r w) (act r u) })
    (λ { (r , v , w , u) → positive-frame v w u }) refl (r , v , w , u)
