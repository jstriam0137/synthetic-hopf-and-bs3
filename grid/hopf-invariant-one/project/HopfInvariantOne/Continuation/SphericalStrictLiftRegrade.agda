{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalStrictLiftRegrade where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.DependentCycleRegrade as Regrade

module At (tower : TowerSix ℓ-zero) where
  private
    module T = TowerSix tower
    module Z (d : ℕ) = H.Construction (Shift.Window.source tower d)
  Cycles : ℕ → Type₀
  Cycles d = Z.Cycles d .fst
  Lift : (d : ℕ) → Cycles d → Type₀
  Lift d x = Σ[ stage ∈ πAb (2 + d) T.X₃ .fst ]
    ((πAbMap (2 + d) (Fiber.projection T.i₁) .fst (x .fst) ≡ πAbMap (2 + d) T.i₂ .fst stage) ×
      Kills T.i₂ (4 + d) × (Σ[ sphere ∈ (S₊∙ (5 + d) →∙ PointedArrow.Cofiber T.i₁) ]
      (Reps.At.cl (3 + d) sphere ≡ D.relative-to-cofiber (2 + d) T.i₁ .fst (x .fst))))
  module Fields (d : ℕ) (x : Cycles d) (σ : Lift d x) where
    stage : πAb (2 + d) T.X₃ .fst
    stage = σ .fst
    projected : πAbMap (2 + d) (Fiber.projection T.i₁) .fst (x .fst) ≡ πAbMap (2 + d) T.i₂ .fst stage
    projected = σ .snd .fst
    ghost : Kills T.i₂ (4 + d)
    ghost = σ .snd .snd .fst
    sphere : S₊∙ (5 + d) →∙ PointedArrow.Cofiber T.i₁
    sphere = σ .snd .snd .snd .fst
    represents : Reps.At.cl (3 + d) sphere ≡ D.relative-to-cofiber (2 + d) T.i₁ .fst (x .fst)
    represents = σ .snd .snd .snd .snd
  module Along = Regrade.Along Cycles Lift
