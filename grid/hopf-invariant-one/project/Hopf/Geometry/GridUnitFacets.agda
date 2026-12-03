{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitFacets where

-- The actual radius-64 real unit vertex, and its compatibility with every
-- maximum face of the other input.  All four dimensions use the same
-- scalar/unit identities and retain every certified output sign.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (znots)
import Cubical.Data.FinData as F
import Cubical.Data.Int as Z
import Cubical.Data.Int.Order as ZO
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Spheres.Index using
  (AlgebraCase; real; complex; quaternionic; octonionic; coordinate-dimension)
open import Hopf.Geometry.GridCells
import Hopf.Geometry.GridCells as Cells
open import Hopf.Geometry.GridBoxes using (Side; low; high; Facet; facet-prop; facet-dec)
open import Hopf.Geometry.GridLabels
open import Hopf.Geometry.GridBoundary using (Boundary)
open import Hopf.Geometry.GridSigns using (HasSign)
import Hopf.Geometry.GridSigns as Signs
open import Hopf.Geometry.GridCoordinateBounds using (endpoint-value; facet-coordinate-value)
open import Hopf.Geometry.GridUnitAlgebra
import Hopf.Algebra.FiniteAlgebra as Algebra

private
  top-index : F.Fin 129
  top-index = F.fromℕ 128

  center-index : F.Fin 129
  center-index = F.fromℕ' 129 64 (64 , refl)

unit-axis : (a : AlgebraCase) → F.Fin (coordinate-dimension a)
unit-axis real = F.zero
unit-axis complex = F.zero
unit-axis quaternionic = F.zero
unit-axis octonionic = F.zero

unit-cell : (a : AlgebraCase) → Signs.At.Grid a 64
unit-cell real = vertex top-index ∷ []
unit-cell complex = vertex top-index ∷ vertex center-index ∷ []
unit-cell quaternionic = vertex top-index ∷ vertex center-index ∷ vertex center-index ∷ vertex center-index ∷ []
unit-cell octonionic = vertex top-index ∷ vertex center-index ∷ vertex center-index ∷ vertex center-index ∷
  vertex center-index ∷ vertex center-index ∷ vertex center-index ∷ vertex center-index ∷ []

unit-facet : (a : AlgebraCase) → Facet (unit-axis a) high (unit-cell a)
unit-facet real = refl
unit-facet complex = refl
unit-facet quaternionic = refl
unit-facet octonionic = refl

unit-boundary : (a : AlgebraCase) → Boundary (unit-cell a)
unit-boundary a = PT.∣ unit-axis a , high , unit-facet a ∣₁

unit-cell-value : (a : AlgebraCase) (b : Signs.At.Choice a 64) →
  Signs.At.value a 64 (unit-cell a) b ≡ scale 64 (vector-unit a)
unit-cell-value real b = funExt λ { F.zero → refl }
unit-cell-value complex b = funExt λ { F.zero → refl ; (F.suc F.zero) → refl }
unit-cell-value quaternionic b = funExt λ
  { F.zero → refl
  ; (F.suc F.zero) → refl
  ; (F.suc (F.suc F.zero)) → refl
  ; (F.suc (F.suc (F.suc F.zero))) → refl
  }
unit-cell-value octonionic b = funExt λ
  { F.zero → refl
  ; (F.suc F.zero) → refl
  ; (F.suc (F.suc F.zero)) → refl
  ; (F.suc (F.suc (F.suc F.zero))) → refl
  ; (F.suc (F.suc (F.suc (F.suc F.zero)))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) → refl
  }

scaled-endpoint-sign : (s : Side) → HasSign s (Z.pos 64 Z.· endpoint-value 64 s)
scaled-endpoint-sign low = ZO.negsuc<-zero {k = 4095}
scaled-endpoint-sign high = ZO.zero-<sucPos {l = 4095}

module Mesh64 (a : AlgebraCase) where
  module G = Signs.At a 64
  open G using (Grid; Axis; Choice; value; product-at; ProductSign; product-labels; CarrierRegion)

  left-unit-product : (p : Grid) (b c : Choice) →
    product-at (unit-cell a) p b c ≡ scale 64 (value p c)
  left-unit-product p b c =
    cong (λ v → Algebra.Integer.vector-product a v (value p c)) (unit-cell-value a b) ∙
    product-scaled-unit-left a 64 (value p c)

  right-unit-product : (p : Grid) (b c : Choice) →
    product-at p (unit-cell a) b c ≡ scale 64 (value p b)
  right-unit-product p b c =
    cong (Algebra.Integer.vector-product a (value p b)) (unit-cell-value a c) ∙
    product-scaled-unit-right a 64 (value p b)

  left-unit-facet-sign : (p : Grid) (i : Axis) (s : Side) →
    Facet i s p → ProductSign (unit-cell a) p i s
  left-unit-facet-sign p i s facet b c =
    subst (HasSign s)
      (sym (cong (λ v → v i) (left-unit-product p b c) ∙
        cong (Z._·_ (Z.pos 64)) (facet-coordinate-value 64 i s p facet c)))
      (scaled-endpoint-sign s)

  right-unit-facet-sign : (p : Grid) (i : Axis) (s : Side) →
    Facet i s p → ProductSign p (unit-cell a) i s
  right-unit-facet-sign p i s facet b c =
    subst (HasSign s)
      (sym (cong (λ v → v i) (right-unit-product p b c) ∙
        cong (Z._·_ (Z.pos 64)) (facet-coordinate-value 64 i s p facet b)))
      (scaled-endpoint-sign s)

  input-facets : Grid → AxisLabels (coordinate-dimension a)
  active (input-facets p) i s = Facet i s p
  active-prop (input-facets p) = λ i s → facet-prop i s p
  active-dec (input-facets p) = λ i s → facet-dec i s p
  opposed (input-facets p) i l h = znots
    (cong Cells.lower (sym l ∙ h) ∙ F.toFromId 128)

  left-unit-carrier-in-input-face : (p r : Grid) →
    CarrierRegion (unit-cell a) p r → LabelsMember (input-facets p) r
  left-unit-carrier-in-input-face p = labels-region-antitone
    {L = input-facets p} {K = product-labels (unit-cell a) p} (left-unit-facet-sign p)

  right-unit-carrier-in-input-face : (p r : Grid) →
    CarrierRegion p (unit-cell a) r → LabelsMember (input-facets p) r
  right-unit-carrier-in-input-face p = labels-region-antitone
    {L = input-facets p} {K = product-labels p (unit-cell a)} (right-unit-facet-sign p)
