{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17RelationFamily where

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

open import Cubical.Foundations.Pointed
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Third
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open Third public using (shift; coordinates)

expression : (i : ℕ) → Col.E.Term (suc (shift i))
expression 0 = Col.relation2
expression 1 = Col.relation4
expression 2 = Col.relation5
expression 3 = Col.relation8
expression 4 = Col.relation9
expression 5 = Col.relation10
expression 6 = Col.relation16
expression (suc (suc (suc (suc (suc (suc (suc n))))))) = Col.relation17

module On (X : Pointed₀) (u : coHomRed 60 ℤ/2 X) where
  private module Q = Eq.At X u
  abstract
    closes : (i : ℕ) → Col.E.evaluate (Gr.shift (CohomologySquares X)) Q.squares (expression i) ≡ 0ₕ∙ (suc (suc (shift i)))
    closes 0 = Q.closes2
    closes 1 = Q.closes4
    closes 2 = Q.closes5
    closes 3 = Q.closes8
    closes 4 = Q.closes9
    closes 5 = Q.closes10
    closes 6 = Q.closes16
    closes (suc (suc (suc (suc (suc (suc (suc n))))))) = Q.closes17

