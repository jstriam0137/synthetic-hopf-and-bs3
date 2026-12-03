{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightRelationStage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real

import HopfInvariantOne.Geometry.EightColumnRestriction as Rows
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
open Family public using (shift; coordinates; expression)

import HopfInvariantOne.Geometry.Degree17EightSphereBoundaries as RowsAtSphere
import HopfInvariantOne.Geometry.Degree17EightRealized as Joint
import HopfInvariantOne.Geometry.EightObservedGenerators as Gen

module At (r : Five.At.Stage.R.RealizationData 59) where
  private module G₀ = Five.At.Stage.R.Chosen 59 r using (module S)
  open RowsAtSphere.At r public using (boundary; restricts)
  module Next where
    module R where
      RealizationData = Joint.At.E.Realization r
      merely-realize = Joint.At.exists r
      module Chosen (s : RealizationData) = Gen.At G₀.S.projection boundary s
        using (module S; module C; layer-generator; generator-restriction; differential-on-generator)
    module Chosen (s : R.RealizationData) where
      module G = R.Chosen s using (module S; module C; layer-generator; generator-restriction; differential-on-generator)
  exists : PT.∥ Next.R.RealizationData ∥₁
  exists = Joint.At.exists r
