{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightSphereBoundaries where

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

private module I = Sphere.Initial 59 using (module S; module C; restriction-zero)

module At (r : Five.At.Stage.R.RealizationData 59) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator; differential-on-generator)
    module F = Cof.PointedArrow G.S.projection using (Cofiber; quotient)
    module M = Rows.At.On G.S.projection I.S.projection G.layer-generator (Five.At.fundamental 59)
      G.differential-on-generator I.restriction-zero using (boundary; restricts)
  boundary : (j : Fin 8) → coHomRed (suc (EM.EMCoordinates.degree coordinates j)) ℤ/2 F.Cofiber
  boundary j = M.boundary (j .fst)
  abstract
    restricts : (j : Fin 8) → coHomFun∙ (suc (shift (j .fst))) F.quotient (boundary j) ≡ 0ₕ∙ (suc (shift (j .fst)))
    restricts j = M.restricts (j .fst)
