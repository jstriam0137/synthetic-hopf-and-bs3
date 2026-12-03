{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.FiniteGridCarrier where

-- The algebra input is a table with three possible modes at each output
-- coordinate, together with finite incidence, boundary and unit implications.
-- It supplies no type-valued section, realization, filler or H-space.

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridBoundary using (Boundary)
open import Hopf.Geometry.GridLabels using (chosen-mode)
open import Hopf.Geometry.GridFiniteSets using (pair-grid-finite; table-finite)
import Hopf.Geometry.GridMultiplicationData as Concrete
import Hopf.Geometry.GridUnitCarrierData as Units

module At (a : AlgebraCase) where
  module D = Concrete.Construction a
    using (dimension; Grid; AmbientInput; AmbientFace; ValidInput;
      ambient-labels; ambient-output-monotone; valid-ambient-output-inside-boundary)
  module U = Units.Construction a
    using (left-unit-input; right-unit-input; ambient-wall-box;
      left-unit-in-ambient-wall; right-unit-in-ambient-wall)

  record Data : Type₀ where
    field
      code : D.AmbientInput → Rectangle D.dimension

    outputBox : D.AmbientInput → Box 128 D.dimension
    outputBox p = rectangle-box 128 (code p)

    field
      monotone : {p q : D.AmbientInput} → D.AmbientFace p q →
        (r : D.Grid) → Member (outputBox p) r → Member (outputBox q) r
      boundary : (p : D.AmbientInput) → D.ValidInput p →
        (r : D.Grid) → Member (outputBox p) r → Boundary r
      leftUnit : (p r : D.Grid) → Member (outputBox (U.left-unit-input p)) r →
        Member (U.ambient-wall-box p) r
      rightUnit : (p r : D.Grid) → Member (outputBox (U.right-unit-input p)) r →
        Member (U.ambient-wall-box p) r

  concrete : Data
  Data.code concrete p = chosen-mode (D.ambient-labels p)
  Data.monotone concrete = D.ambient-output-monotone
  Data.boundary concrete = D.valid-ambient-output-inside-boundary
  Data.leftUnit concrete = U.left-unit-in-ambient-wall
  Data.rightUnit concrete = U.right-unit-in-ambient-wall

  abstract
    inputDomainFinite : isFinSet D.AmbientInput
    inputDomainFinite = pair-grid-finite 128 D.dimension

    inputTableFinite : isFinSet (D.AmbientInput → Rectangle D.dimension)
    inputTableFinite = table-finite 128 D.dimension

  module Structure (algebra : Data) where
    open Data algebra public
