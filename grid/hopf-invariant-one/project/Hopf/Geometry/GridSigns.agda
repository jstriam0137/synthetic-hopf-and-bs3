{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridSigns where

-- Integral vertex tests for each of the four actual coordinate algebras.
-- These are finite decidable predicates; no table of product cells is
-- generated.  Nonempty output labels require a later margin proof.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.Data.FinData as F
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Int using (ℤ; pos; _-_)
import Cubical.Data.Int.Order as Z
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec)
open import Hopf.Spheres.Index using (AlgebraCase; coordinate-dimension)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes using (Side; low; high)
open import Hopf.Geometry.GridLabels
open import Hopf.Geometry.GridFinite using (all-choices-dec)
import Hopf.Algebra.FiniteAlgebra as Algebra

integer-vertex : {N n : ℕ} (offset : ℕ) → Cell N n → VertexChoice n → F.Fin n → ℤ
integer-vertex offset p b i = pos (F.toℕ (vertex-vector p b i)) - pos offset

integer-vertex-lift : {N n : ℕ} (offset : ℕ) {p q : Cell N n}
  (h : Face p q) (b : VertexChoice n) →
  integer-vertex offset p b ≡ integer-vertex offset q (choice-lift h b)
integer-vertex-lift offset h b = funExt λ i →
  cong (λ j → pos (F.toℕ j) - pos offset)
    (line-vertex-lift (face-coordinate h i) (b i))

HasSign : Side → ℤ → Type₀
HasSign low z = z Z.< pos 0
HasSign high z = pos 0 Z.< z

sign-prop : (s : Side) (z : ℤ) → isProp (HasSign s z)
sign-prop low z = Z.isProp< {m = z} {n = pos 0}
sign-prop high z = Z.isProp< {m = pos 0} {n = z}

sign-dec : (s : Side) (z : ℤ) → Dec (HasSign s z)
sign-dec low z = Z.<Dec z (pos 0)
sign-dec high z = Z.<Dec (pos 0) z

sign-opposed : {z : ℤ} → HasSign low z → HasSign high z → ⊥
sign-opposed l h = Z.isAsym< l (Z.<-weaken h)

module At (a : AlgebraCase) (radius : ℕ) where
  dimension : ℕ
  dimension = coordinate-dimension a
  mesh : ℕ
  mesh = radius + radius
  Grid : Type₀
  Grid = Cell mesh dimension
  Axis : Type₀
  Axis = F.Fin dimension
  Choice : Type₀
  Choice = VertexChoice dimension

  value : Grid → Choice → Algebra.Integer.Coordinates a
  value = integer-vertex radius

  product-at : Grid → Grid → Choice → Choice → Algebra.Integer.Coordinates a
  product-at p q b c = Algebra.Integer.vector-product a (value p b) (value q c)

  ProductSign : Grid → Grid → Axis → Side → Type₀
  ProductSign p q i s = (b c : Choice) → HasSign s (product-at p q b c i)

  product-sign-prop : (p q : Grid) (i : Axis) (s : Side) → isProp (ProductSign p q i s)
  product-sign-prop p q i s = isPropΠ λ b → isPropΠ λ c → sign-prop s _

  product-sign-dec : (p q : Grid) (i : Axis) (s : Side) → Dec (ProductSign p q i s)
  product-sign-dec p q i s =
    all-choices-dec (λ b → (c : Choice) → HasSign s (product-at p q b c i))
      (λ b → all-choices-dec (λ c → HasSign s (product-at p q b c i))
        (λ c → sign-dec s (product-at p q b c i)))

  product-sign-opposed : (p q : Grid) (i : Axis) →
    ProductSign p q i low → ProductSign p q i high → ⊥
  product-sign-opposed p q i l h =
    sign-opposed (l (λ _ → false) (λ _ → false)) (h (λ _ → false) (λ _ → false))

  product-labels : Grid → Grid → AxisLabels dimension
  active (product-labels p q) = ProductSign p q
  active-prop (product-labels p q) = product-sign-prop p q
  active-dec (product-labels p q) = product-sign-dec p q
  opposed (product-labels p q) = product-sign-opposed p q

  product-at-lift : {p p' q q' : Grid} (h : Face p p') (k : Face q q')
    (b c : Choice) →
    product-at p q b c ≡ product-at p' q' (choice-lift h b) (choice-lift k c)
  product-at-lift h k b c = cong₂ (Algebra.Integer.vector-product a)
    (integer-vertex-lift radius h b) (integer-vertex-lift radius k c)

  product-sign-face : {p p' q q' : Grid} → Face p p' → Face q q' →
    (i : Axis) (s : Side) → ProductSign p' q' i s → ProductSign p q i s
  product-sign-face h k i s sign b c =
    subst (HasSign s) (sym (cong (λ v → v i) (product-at-lift h k b c)))
      (sign (choice-lift h b) (choice-lift k c))

  CarrierRegion : Grid → Grid → Grid → Type₀
  CarrierRegion p q = LabelsMember (product-labels p q)

  carrier-region-prop : (p q r : Grid) → isProp (CarrierRegion p q r)
  carrier-region-prop p q = labels-member-prop (product-labels p q)

  carrier-region-dec : (p q r : Grid) → Dec (CarrierRegion p q r)
  carrier-region-dec p q = labels-member-dec (product-labels p q)

  carrier-region-down : (p q : Grid) {r r' : Grid} →
    Face r r' → CarrierRegion p q r' → CarrierRegion p q r
  carrier-region-down p q = labels-down (product-labels p q)

  -- Smaller input cells preserve every sign of the larger ones and may
  -- certify more signs.  Their output rectangular regions are included.
  carrier-region-monotone : {p p' q q' : Grid} → Face p p' → Face q q' →
    (r : Grid) → CarrierRegion p q r → CarrierRegion p' q' r
  carrier-region-monotone {p} {p'} {q} {q'} h k =
    labels-region-antitone {L = product-labels p' q'} {K = product-labels p q}
      (product-sign-face h k)
