{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitCarrierData where

-- Raw-grid unit-side comparison carriers.  Boundary validity is a
-- separate proposition, exactly as in GridMultiplicationData.
open import Cubical.Foundations.Prelude
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridLabels
open import Hopf.Geometry.GridBoundary
import Hopf.Geometry.GridBoxAssembly as Boxes
import Hopf.Geometry.GridUnitFacets as Unit
import Hopf.Geometry.GridMultiplicationData as Data

module Construction (a : AlgebraCase) where
  module D = Data.Construction a
  module U = Unit.Mesh64 a
  open D using (Grid; AmbientInput; AmbientFace; ValidInput)

  unit-grid : Grid
  unit-grid = Unit.unit-cell a

  left-unit-input right-unit-input : Grid → AmbientInput
  left-unit-input p = unit-grid , p
  right-unit-input p = p , unit-grid

  left-unit-face : {p q : Grid} → Face p q → AmbientFace (left-unit-input p) (left-unit-input q)
  left-unit-face h = face-refl unit-grid , h

  right-unit-face : {p q : Grid} → Face p q → AmbientFace (right-unit-input p) (right-unit-input q)
  right-unit-face h = h , face-refl unit-grid

  left-unit-valid : (p : Grid) → Boundary p → ValidInput (left-unit-input p)
  left-unit-valid p h = Unit.unit-boundary a , h

  right-unit-valid : (p : Grid) → Boundary p → ValidInput (right-unit-input p)
  right-unit-valid p h = h , Unit.unit-boundary a

  ambient-wall-labels : Grid → AxisLabels D.dimension
  ambient-wall-labels = U.input-facets

  ambient-wall-box : Grid → Box 128 D.dimension
  ambient-wall-box p = rectangle-box 128 (chosen-mode (ambient-wall-labels p))

  ambient-wall-here : (p : Grid) → Member (ambient-wall-box p) p
  ambient-wall-here p = labels-to-box (ambient-wall-labels p) p (λ i s h → h)

  ambient-span-in-wall : {p q : Grid} → Face q p → Member (ambient-wall-box p) q
  ambient-span-in-wall {p} {q} h = member-down (ambient-wall-box p) h (ambient-wall-here p)

  ambient-wall-monotone : {p q : Grid} → Face p q → (r : Grid) →
    Member (ambient-wall-box p) r → Member (ambient-wall-box q) r
  ambient-wall-monotone {p} {q} h r member = labels-to-box (ambient-wall-labels q) r
    (labels-region-antitone {L = ambient-wall-labels q} {K = ambient-wall-labels p}
      (λ i s facet → facet-down i s h facet) r (box-to-labels (ambient-wall-labels p) r member))

  ambient-wall-assembly : (p : Grid) → Boxes.Assembly (ambient-wall-box p)
  ambient-wall-assembly p = Boxes.assemble D.dimension (ambient-wall-box p)

  valid-wall-inside-boundary : (p : Grid) → Boundary p →
    (r : Grid) → Member (ambient-wall-box p) r → Boundary r
  valid-wall-inside-boundary p valid = D.wall-box-inside-boundary (p , valid)

  left-unit-in-ambient-wall : (p r : Grid) →
    Member (D.ambient-output-box (left-unit-input p)) r → Member (ambient-wall-box p) r
  left-unit-in-ambient-wall p r member = labels-to-box (ambient-wall-labels p) r
    (U.left-unit-carrier-in-input-face p r
      (box-to-labels (D.ambient-labels (left-unit-input p)) r member))

  right-unit-in-ambient-wall : (p r : Grid) →
    Member (D.ambient-output-box (right-unit-input p)) r → Member (ambient-wall-box p) r
  right-unit-in-ambient-wall p r member = labels-to-box (ambient-wall-labels p) r
    (U.right-unit-carrier-in-input-face p r
      (box-to-labels (D.ambient-labels (right-unit-input p)) r member))
