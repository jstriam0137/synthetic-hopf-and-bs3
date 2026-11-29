{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitPrincipalCarriers where

-- Principal carriers of the two genuine unit embeddings Grid → Grid×Grid.
-- Rank preservation is global on the raw source grid.  Boundary validity
-- enters only the maps into the axis and product-boundary regions.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (_+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridBoundary
open import Hopf.Geometry.GridOrder using (face-classify)
import Hopf.Geometry.GridProductCells as Product
import Hopf.Geometry.GridUnitFacets as Unit
import Hopf.Geometry.GridUnitCarrierData as Sides
import Hopf.Geometry.GridUnitAxisMaps as AxisMaps
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Carriers.BoundedSectionPrincipal as Principal

data UnitSide : Type₀ where
  left right : UnitSide

dimension-below-nine : (a : AlgebraCase) → coordinate-dimension a O.< 9
dimension-below-nine real = 7 , refl
dimension-below-nine complex = 6 , refl
dimension-below-nine quaternionic = 4 , refl
dimension-below-nine octonionic = 0 , refl

module Construction (a : AlgebraCase) where
  module D = Data.Construction a
  module U = Sides.Construction a
  module A = AxisMaps.Construction a
  module Target = Core.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank
  module P = Principal.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-face-refl D.ambient-rank D.ambient-proper-prop
    D.ambient-face-then-proper snd

  embed : UnitSide → D.Grid → D.AmbientInput
  embed left = U.left-unit-input
  embed right = U.right-unit-input

  moving fixed : UnitSide → D.AmbientInput → D.Grid
  moving left = snd
  moving right = fst
  fixed left = fst
  fixed right = snd

  embed-face : (side : UnitSide) {p q : D.Grid} → Face p q →
    D.AmbientFace (embed side p) (embed side q)
  embed-face left = U.left-unit-face
  embed-face right = U.right-unit-face

  embed-proper : (side : UnitSide) {p q : D.Grid} → ProperFace p q →
    D.AmbientProper (embed side p) (embed side q)
  embed-proper left = A.left-proper
  embed-proper right = A.right-proper

  embed-rank : (side : UnitSide) (p : D.Grid) → D.ambient-rank (embed side p) ≡ rank p
  embed-rank left = A.left-rank
  embed-rank right = A.right-rank

  moving-embed : (side : UnitSide) (p : D.Grid) → moving side (embed side p) ≡ p
  moving-embed left p = refl
  moving-embed right p = refl

  face-to-unit : {p : D.Grid} → Face p U.unit-grid → p ≡ U.unit-grid
  face-to-unit {p} h with face-classify h
  ... | inl eq = eq
  ... | inr proper = Empty.rec (O.¬-<-zero
    (subst (rank p O.<_) (AxisMaps.unit-rank-zero a) (snd proper)))

  ambient-classify : {q p : D.AmbientInput} → D.AmbientFace q p →
    (q ≡ p) ⊎ D.AmbientProper q p
  ambient-classify {q} {p} h with face-classify (Product.face-join (fst h) (snd h))
  ... | inl eq = inl (isoFunInjective
    (Product.grid-product-iso 128 D.dimension D.dimension) q p eq)
  ... | inr proper = inr (h , subst2 O._<_
    (Product.join-rank (fst q) (snd q)) (Product.join-rank (fst p) (snd p)) (snd proper))

  Axis : UnitSide → D.AmbientInput → Type₀
  Axis side q = fixed side q ≡ U.unit-grid

  AxisBoundary : UnitSide → D.AmbientInput → Type₀
  AxisBoundary side q = Axis side q × Boundary (moving side q)

  axis-prop : (side : UnitSide) (q : D.AmbientInput) → isProp (Axis side q)
  axis-prop side q = cell-set 128 D.dimension (fixed side q) U.unit-grid

  axis-boundary-prop : (side : UnitSide) (q : D.AmbientInput) → isProp (AxisBoundary side q)
  axis-boundary-prop side q = isProp× (axis-prop side q) (boundary-prop (moving side q))

  axis-boundary-down : (side : UnitSide) {q p : D.AmbientInput} →
    D.AmbientFace q p → AxisBoundary side p → AxisBoundary side q
  axis-boundary-down left h member =
    face-to-unit (subst (Face _) (fst member) (fst h)) , boundary-down (snd h) (snd member)
  axis-boundary-down right h member =
    face-to-unit (subst (Face _) (fst member) (snd h)) , boundary-down (fst h) (snd member)

  axis-in-product-boundary : (side : UnitSide) (q : D.AmbientInput) → AxisBoundary side q → D.ValidInput q
  axis-in-product-boundary left q member =
    subst Boundary (sym (fst member)) (Unit.unit-boundary a) , snd member
  axis-in-product-boundary right q member =
    snd member , subst Boundary (sym (fst member)) (Unit.unit-boundary a)

  axis-in-positive-cap : (side : UnitSide) (q : D.AmbientInput) → Axis side q →
    Facet (Unit.unit-axis a) high (fixed side q)
  axis-in-positive-cap side q eq =
    subst (Facet (Unit.unit-axis a) high) (sym eq) (Unit.unit-facet a)

  T : UnitSide → D.Grid → D.AmbientInput → Type₀
  T side p q = D.AmbientFace q (embed side p)

  propT : (side : UnitSide) (p : D.Grid) (q : D.AmbientInput) → isProp (T side p q)
  propT side p q = D.ambient-face-prop q (embed side p)

  inside : (side : UnitSide) (q p : D.Grid) → ProperFace q p →
    (r : D.AmbientInput) → T side q r → T side p r
  inside side q p h r member = D.ambient-face-trans member (embed-face side (fst h))

  selected : (side : UnitSide) (p : D.Grid) → Target.Certificate (T side p) (embed side p)
  selected side p q h = h

  carrier-in-axis : (side : UnitSide) (p : D.Grid) → Boundary p →
    (q : D.AmbientInput) → T side p q → AxisBoundary side q
  carrier-in-axis left p valid q h = face-to-unit (fst h) , boundary-down (snd h) valid
  carrier-in-axis right p valid q h = face-to-unit (snd h) , boundary-down (fst h) valid

  carrier-in-product-boundary : (side : UnitSide) (p : D.Grid) → Boundary p →
    (q : D.AmbientInput) → T side p q → D.ValidInput q
  carrier-in-product-boundary side p valid q h =
    axis-in-product-boundary side q (carrier-in-axis side p valid q h)

  module At (side : UnitSide) (p : D.Grid) where
    module Cell = P.Principal (T side p) (propT side p)
      (λ h k → D.ambient-face-trans h k) (embed side p)
      (D.ambient-face-refl (embed side p)) (λ q h → ambient-classify h)

    rank-below-nine : D.ambient-rank (embed side p) O.< 9
    rank-below-nine = subst (O._< 9) (sym (embed-rank side p))
      (O.≤<-trans (rank-bound p) (dimension-below-nine a))

    module Value (X : Type₀) where
      module Proof = Cell.Target X
      abstract
        solid : isEquiv (Target.const9 (T side p) {X = X})
        solid = Proof.principal9 rank-below-nine
