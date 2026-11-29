{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.FramePlane where

-- Flatten the actual direction family on each polar join, then collect
-- the moving cells.  The left total contracts, the right total is the
-- two-point square bundle, and the edge is its actual marked cover.
-- These geometric comparisons identify the universal frame total with
-- the retained triple-join projective plane.

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout as Pushout
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin; Plane)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.Directions
import SyntheticGeometry.BS3.Polar.PlaneCofiber as Cone
import SyntheticGeometry.Cellular.BoundaryCochains as Boundary

module Cells = Boundary.Family polar-base
  (λ b → (b .fst .fst) × polar-circle b)
  (λ b → b .fst .fst) polar-circle
  (λ _ → fst) (λ _ → snd)
  (λ b z → Direction b (Join.joinPushout≃join (b .fst .fst) (polar-circle b) .fst z))

RawLeft : Type₁
RawLeft = Cells.Vertices

RawRight : Type₁
RawRight = Cells.Disks

RawEdges : Type₁
RawEdges = Cells.Boundary

total-flatten : polar-frame-total ≃ Pushout.Pushout Cells.source Cells.target
total-flatten = compEquiv
  (Σ-cong-equiv-snd (λ b → invEquiv
    (Σ-cong-equiv-fst {B = Direction b} (Join.joinPushout≃join (b .fst .fst) (polar-circle b)))))
  Cells.total-chart

private
  left-reorder : Iso RawLeft
    (Σ[ m ∈ Cone.Marked ] Σ[ k ∈ polar-coeff (m .fst) ] Direction (m .fst , k) (Join.inl (m .snd)))
  left-reorder .Iso.fun ((T , k) , v , q) = (T , v) , k , q
  left-reorder .Iso.inv ((T , v) , k , q) = (T , k) , v , q
  left-reorder .Iso.sec _ = refl
  left-reorder .Iso.ret _ = refl

  left-center-contractible : isContr
    (Σ[ k ∈ polar-coeff two-point-origin ] Direction (two-point-origin , k)
      (Join.inl (Cone.marked-contractible .fst .snd)))
  left-center-contractible = isOfHLevelRespectEquiv 0
    (invEquiv (Σ-cong-equiv-snd left-fibre)) (isContrSingl (polar-point two-point-origin))

raw-left-contractible : isContr RawLeft
raw-left-contractible = isOfHLevelRespectEquiv 0
  (invEquiv (compEquiv (isoToEquiv left-reorder) (Σ-contractFst Cone.marked-contractible)))
  left-center-contractible

private
  right-reorder : Iso RawRight
    (Σ[ T ∈ TwoPointSets ] Σ[ w ∈ singl (polar-point T) ] Direction (T , w .fst) (Join.inr (w .snd)))
  right-reorder .Iso.fun ((T , k) , y , q) = T , (k , y) , q
  right-reorder .Iso.inv (T , (k , y) , q) = (T , k) , y , q
  right-reorder .Iso.sec _ = refl
  right-reorder .Iso.ret _ = refl

read-right : RawRight ≃ Cone.Line
read-right = compEquiv (isoToEquiv right-reorder)
  (Σ-cong-equiv-snd (λ T → compEquiv
    (Σ-contractFst (isContrSingl (polar-point T))) (direction-at-mark T)))

LabelRight : RawRight → Type₀
LabelRight w = w .fst .fst .fst

LineLabel : Cone.Line → Type₀
LineLabel w = w .fst .fst

private
  marked-right-reorder : Iso Cells.RightBoundary (Σ RawRight LabelRight)
  marked-right-reorder .Iso.fun (b , (v , y) , q) = (b , y , q) , v
  marked-right-reorder .Iso.inv ((b , y , q) , v) = b , (v , y) , q
  marked-right-reorder .Iso.sec _ = refl
  marked-right-reorder .Iso.ret _ = refl

cross-and-mark : RawEdges ≃ Σ RawRight LabelRight
cross-and-mark = compEquiv Cells.change-side (isoToEquiv marked-right-reorder)

cross-readback : (e : RawEdges) → cross-and-mark .fst e .fst ≡ Cells.target e
cross-readback e = refl

read-edge : RawEdges ≃ Σ Cone.Line LineLabel
read-edge = compEquiv cross-and-mark
  (Σ-cong-equiv read-right (λ w → idEquiv (LabelRight w)))

private
  module SquareProduct = Cone.Product Cone.Square

  square-mark-reorder : Iso (Σ[ T ∈ TwoPointSets ] (T .fst × Cone.Square T))
    (Σ Cone.Line LineLabel)
  square-mark-reorder .Iso.fun (T , v , s) = (T , s) , v
  square-mark-reorder .Iso.inv ((T , s) , v) = T , v , s
  square-mark-reorder .Iso.sec _ = refl
  square-mark-reorder .Iso.ret _ = refl

mark-square : Cone.Square two-point-origin ≃ Σ Cone.Line LineLabel
mark-square = compEquiv SquareProduct.marked-product (isoToEquiv square-mark-reorder)

private
  edge-equivalence : RawEdges ≃ Cone.Square two-point-origin
  edge-equivalence = compEquiv read-edge (invEquiv mark-square)

  edge-square : read-right .fst ∘ Cells.target ≡ Cone.cover ∘ edge-equivalence .fst
  edge-square = funExt λ e → sym (cong fst (secEq mark-square (read-edge .fst e)))

  cells-to-cone : Pushout.Pushout Cells.target Cells.source ≃ Cone.PlaneCone
  cells-to-cone = Pushout.pushoutEquiv Cells.target Cells.source Cone.cover (λ _ → tt)
    edge-equivalence read-right (isContr→≃Unit raw-left-contractible) edge-square refl

private
  assembled-plane-equivalence : polar-frame-total ≃ Plane
  assembled-plane-equivalence = compEquiv total-flatten
    (compEquiv (Pushout.symPushout Cells.source Cells.target)
      (compEquiv cells-to-cone (invEquiv Cone.plane-as-cone)))

polar-frame-plane-map : polar-frame-total → Plane
polar-frame-plane-map = assembled-plane-equivalence .fst

abstract
  polar-frame-plane-is-equiv : isEquiv polar-frame-plane-map
  polar-frame-plane-is-equiv = assembled-plane-equivalence .snd

polar-frame-plane : polar-frame-total ≃ Plane
polar-frame-plane = polar-frame-plane-map , polar-frame-plane-is-equiv
