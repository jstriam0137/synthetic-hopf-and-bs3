{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SingleEMSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (isContrFin1)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17InitialCofiberEvaluation as Factor
import HopfInvariantOne.Geometry.Degree16UniversalExpressionPullback as Pull
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Fun
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMCohomologyRange as Range
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.Degree17AntecedentFromLayer as Need
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.Degree17SecondLayerEquations as Eq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

private
  module I = Sphere.Initial 59 using (module C; module S; coordinate)
  V = EM∙ ℤ/2 60
  read = I.coordinate ∘∙ I.S.layer-evaluation
  u : coHomRed 60 ℤ/2 V
  u = ST.∣ idfun∙ V ∣₂
  ops = Eq.At.squares V u

-- Only H⁷⁶(K(F₂,60)) needs generation in this base obstruction.
SingleEMSpan = (x : coHomRed 76 ℤ/2 V) → PT.∥ Σ[ t ∈ Col.E.Term 75 ]
  Col.E.evaluate (Gr.shift (R.CohomologySquares V)) ops t ≡ x ∥₁
abstract
  suffices : SingleEMSpan → Need.LayerSpan
  suffices span x with Factor.represents x
  ... | z , proof = PT.map (λ { (t , eq) → t , sym (Pull.At.compare read t)
    ∙ cong (coHomFun∙ 76 read) eq ∙ proof }) (span z)
