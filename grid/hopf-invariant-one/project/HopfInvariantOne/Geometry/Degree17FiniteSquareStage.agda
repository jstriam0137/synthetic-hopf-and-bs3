{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17FiniteSquareStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; <-irrefl)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real

-- The five positive dyadic squares in internal degrees through 17.
private
  offset : ℕ → ℕ
  offset zero = 0
  offset (suc j) = suc (2 · offset j)

shift : Fin 5 → ℕ
shift j = offset (j .fst)

module At (n : ℕ) where
  private module I = Sphere.Initial n
  N = suc n
  L : EM.EMCoordinates
  L .EM.EMCoordinates.count = 5
  L .EM.EMCoordinates.degree j = n + suc (shift j)

  fundamental : coHomRed N ℤ/2 I.C.Cofiber
  fundamental = ST.∣ I.coordinate ∘∙ I.S.layer-evaluation ∣₂

  square : (j : Fin 5) → coHomRed (suc (EM.EMCoordinates.degree L j)) ℤ/2 I.C.Cofiber
  square j = Sq.SqRed⁺ N (suc (shift j)) fundamental

  private
    above : (t : ℕ) → N < suc (n + suc t)
    above t = t , solveℕ!

  cycle : (j : Fin 5) → coHomFun∙ (suc (EM.EMCoordinates.degree L j)) I.C.quotient (square j)
    ≡ 0ₕ∙ (suc (EM.EMCoordinates.degree L j))
  cycle j = I.other-degree (EM.EMCoordinates.degree L j)
    (λ p → <-irrefl (subst (N <_) p (above (shift j)))) _

  module Stage = Real.RealizedExpressions I.S.projection L square cycle

  -- A single choice of all five observations and their actual connecting equations.
  finite-stage : PT.∥ Stage.R.RealizationData ∥₁
  finite-stage = Stage.R.merely-realize

  module On (r : Stage.R.RealizationData) where
    open Stage.R.Chosen r public using (layer-generator; differential-on-generator; geometric-differential-on-generator)
    open Stage.Chosen r public using (differential-on-expression)
