{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Action where

-- The literal signed-axis action of the three quaternionic generators.
-- This action is constructed from the checked finite group; its group law,
-- sign projection and antipodal naturality use finite rotation data.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; _and_; _or_; not)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as BO

Axis : Type₀
Axis = Fin 3

x-axis y-axis z-axis : Axis
x-axis = literal 2 0
y-axis = literal 2 1
z-axis = literal 2 2

Vertex : Type₀
Vertex = Axis × Bool

antipode : Vertex → Vertex
antipode (i , s) = i , not s

quarter-turn : Vertex → Vertex
quarter-turn (i , s) with toℕ i
... | 0 = y-axis , s
... | 1 = x-axis , not s
... | _ = z-axis , s

half-turn : Vertex → Vertex
half-turn (i , s) with toℕ i
... | 0 = y-axis , not s
... | 1 = x-axis , not s
... | _ = z-axis , not s

third-turn : Vertex → Vertex
third-turn (i , s) with toℕ i
... | 0 = y-axis , s
... | 1 = z-axis , s
... | _ = x-axis , s

repeat-turn : ℕ → (Vertex → Vertex) → Vertex → Vertex
repeat-turn zero f v = v
repeat-turn (suc n) f v = f (repeat-turn n f v)

rotate : BO.Form → Vertex → Vertex
rotate (t , j , i) v = repeat-turn (toℕ i) quarter-turn
  (repeat-turn (toℕ j) half-turn (repeat-turn (toℕ t) third-turn v))

rotate-axis : BO.Form → Axis → Axis
rotate-axis g i = fst (rotate g (i , true))

vertex-eqb : Vertex → Vertex → Bool
vertex-eqb (i , s) (j , t) = eq-fin 3 i j and bool-eqb s t

vertex-eqb-sound : (v w : Vertex) → vertex-eqb v w ≡ true → v ≡ w
vertex-eqb-sound (i , s) (j , t) h k =
  eq-fin-sound 3 i j (fst parts) k , bool-eqb-sound s t (snd parts) k
  where parts = both-true (eq-fin 3 i j) (bool-eqb s t) h

vertex-exhaustion : Exhaustion Vertex
vertex-exhaustion = product-exhaustion (fin-exhaustion 3) bool-exhaustion

form-exhaustion : Exhaustion BO.Form
form-exhaustion = triple-exhaustion 3 2 8

rotate-identity : (v : Vertex) → rotate BO.identity v ≡ v
rotate-identity v = refl

private
  RespectsProduct : BO.Form → Type₀
  RespectsProduct g = (h : BO.Form) (v : Vertex)
    → rotate (BO.multiply g h) v ≡ rotate g (rotate h v)

  respects-identity : RespectsProduct BO.identity
  respects-identity h v = cong (λ k → rotate k v) (BO.left-identity h)

  respects-product : (g h : BO.Form) → RespectsProduct g → RespectsProduct h
    → RespectsProduct (BO.multiply g h)
  respects-product g h pg ph k v =
    cong (λ l → rotate l v) (sym (BO.associative g h k))
    ∙ pg (BO.multiply h k) v
    ∙ cong (rotate g) (ph k v)
    ∙ sym (pg h (rotate k v))

  generator-source generator-target : BO.Form → BO.Form × Vertex → Vertex
  generator-source g (h , v) = rotate (BO.multiply g h) v
  generator-target g (h , v) = rotate g (rotate h v)

  generators : Exhaustion (BO.Form × Vertex)
  generators = product-exhaustion form-exhaustion vertex-exhaustion

  abstract
    rotation-a : RespectsProduct BO.a
    rotation-a h v = check-equality generators vertex-eqb vertex-eqb-sound
      (generator-source BO.a) (generator-target BO.a) refl (h , v)

    rotation-u : RespectsProduct BO.u
    rotation-u h v = check-equality generators vertex-eqb vertex-eqb-sound
      (generator-source BO.u) (generator-target BO.u) refl (h , v)

    rotation-c : RespectsProduct BO.c
    rotation-c h v = check-equality generators vertex-eqb vertex-eqb-sound
      (generator-source BO.c) (generator-target BO.c) refl (h , v)

abstract
  rotate-product : (g h : BO.Form) (v : Vertex)
    → rotate (BO.multiply g h) v ≡ rotate g (rotate h v)
  rotate-product = BO.normal-form-induction RespectsProduct respects-identity
    rotation-a rotation-u rotation-c respects-product

  rotate-projects : (g : BO.Form) (v : Vertex)
    → fst (rotate g v) ≡ rotate-axis g (fst v)
  rotate-projects g v = check-equality
    (product-exhaustion form-exhaustion vertex-exhaustion)
    (eq-fin 3) (eq-fin-sound 3)
    (λ { (g , v) → fst (rotate g v) })
    (λ { (g , v) → rotate-axis g (fst v) }) refl (g , v)

  rotate-antipode : (g : BO.Form) (v : Vertex)
    → rotate g (antipode v) ≡ antipode (rotate g v)
  rotate-antipode g v = check-equality
    (product-exhaustion form-exhaustion vertex-exhaustion)
    vertex-eqb vertex-eqb-sound
    (λ { (g , v) → rotate g (antipode v) })
    (λ { (g , v) → antipode (rotate g v) }) refl (g , v)

axis-identity : (i : Axis) → rotate-axis BO.identity i ≡ i
axis-identity i = refl

axis-product : (g h : BO.Form) (i : Axis)
  → rotate-axis (BO.multiply g h) i ≡ rotate-axis g (rotate-axis h i)
axis-product g h i = cong fst (rotate-product g h (i , true))
  ∙ rotate-projects g (rotate h (i , true))

vertex-action-equiv : (g : BO.Form) → Vertex ≃ Vertex
vertex-action-equiv g = isoToEquiv (iso (rotate g) (rotate (BO.inverse g))
  (λ v → sym (rotate-product g (BO.inverse g) v)
    ∙ cong (λ h → rotate h v) (BO.right-inverse g))
  (λ v → sym (rotate-product (BO.inverse g) g v)
    ∙ cong (λ h → rotate h v) (BO.left-inverse g)))

axis-action-equiv : (g : BO.Form) → Axis ≃ Axis
axis-action-equiv g = isoToEquiv (iso (rotate-axis g) (rotate-axis (BO.inverse g))
  (λ v → sym (axis-product g (BO.inverse g) v)
    ∙ cong (λ h → rotate-axis h v) (BO.right-inverse g))
  (λ v → sym (axis-product (BO.inverse g) g v)
    ∙ cong (λ h → rotate-axis h v) (BO.left-inverse g)))

fixes-frame : BO.Form → Bool
fixes-frame g = all-fin 3 (λ i → vertex-eqb (rotate g (i , true)) (i , true))

abstract
  frame-kernel : (g : BO.Form) → fixes-frame g ≡
    (BO.form-eqb g BO.identity or BO.form-eqb g BO.minus-one)
  frame-kernel = check-equality form-exhaustion bool-eqb bool-eqb-sound
    fixes-frame (λ g → BO.form-eqb g BO.identity or BO.form-eqb g BO.minus-one) refl
