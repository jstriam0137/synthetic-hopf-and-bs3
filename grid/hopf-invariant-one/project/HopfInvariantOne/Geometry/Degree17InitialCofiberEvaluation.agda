{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17InitialCofiberEvaluation where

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
import HopfInvariantOne.Geometry.Degree76CoordinateRepresentation as Rep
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
  module I = Sphere.Initial 59 using (module C; module S; coordinates; coordinate; observations)
  V = EM∙ ℤ/2 60
  P = EM.EMProduct I.coordinates
  ev = I.S.layer-evaluation
  read = I.coordinate ∘∙ ev
  insert : V →∙ P
  insert .fst x j = x
  insert .snd = refl
  module F = Fun.Functor ℤ/2 76
  e : coHomRed 76 ℤ/2 P ≃ coHomRed 76 ℤ/2 I.C.Cofiber
  e = Range.Layer.R.layer-cohomology-equivalence I.observations 58 (Conn.connected-type-≤ 60 61 (1 , refl) (sphereConnected 60)) (λ _ → ≤-refl) ℤ/2 76 (42 , refl) .fst

  agrees : (x : coHomRed 76 ℤ/2 P) → e .fst x ≡ coHomFun∙ 76 ev x
  agrees = funExt⁻ (Range.Layer.R.layer-cohomology-is-actual-pullback I.observations 58 (Conn.connected-type-≤ 60 61 (1 , refl) (sphereConnected 60)) (λ _ → ≤-refl) ℤ/2 76 (42 , refl))

  sec : (v : coHomRed 76 ℤ/2 P) → coHomFun∙ 76 I.coordinate (coHomFun∙ 76 insert v) ≡ v
  sec v = F.compose I.coordinate insert v ∙ F.homotopy (insert ∘∙ I.coordinate) (idfun∙ P)
    (λ a → funExt λ j → cong a (isContrFin1 .snd j)) v ∙ F.identity P v
abstract
  represents : (x : coHomRed 76 ℤ/2 I.C.Cofiber) →
    Σ[ z ∈ coHomRed 76 ℤ/2 V ] coHomFun∙ 76 read z ≡ x
  represents = Rep.At.represents ev I.coordinate insert sec e agrees

