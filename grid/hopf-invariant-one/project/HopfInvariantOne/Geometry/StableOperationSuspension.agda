{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-standard-suspension)
import HopfInvariantOne.Geometry.GradedSquareSpan as G
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Layers
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Coh
import HopfInvariantOne.Geometry.StableOperationLayerBoundary as Linear
import HopfInvariantOne.Geometry.StableReducedOperationAction as Action
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module On (X : Pointed₀) where
  private
    Y = Susp∙ (typ X)
    suspension : G.SquareMap (Layers.CohomologySquares X) (G.shift (Layers.CohomologySquares Y))
    G.SquareMap.component suspension n = Coh.Suspension.up ℤ/2 n
    G.SquareMap.commutes suspension n i x = sym (SqRed⁺-standard-suspension n i x)
  module In (k e : ℕ) (stable : e < suc k) (higher : e < suc (suc k)) (θ : Op.Operations e .fst) where
    private
      module U = Coh.Suspension ℤ/2 (suc k) using (up; down; up-down)
      module V = Coh.Suspension ℤ/2 (suc k + e) using (up; down; up-down; up-injective)
      lo = Action.At.On.action k e stable θ X
      hi = Action.At.On.action (suc k) e higher θ Y
    abstract
      up : (x : coHomRed (suc k) ℤ/2 X) → V.up .fst (lo .fst x) ≡ hi .fst (U.up .fst x)
      up x = Linear.On.In.linear suspension k e stable higher x θ
      down : (x : coHomRed (suc (suc k)) ℤ/2 Y) → V.down {A = X} .fst (hi .fst x) ≡ lo .fst (U.down {A = X} .fst x)
      down x = V.up-injective {A = X} (V.up-down {A = X} (hi .fst x)
        ∙ cong (hi .fst) (sym (U.up-down {A = X} x)) ∙ sym (up (U.down {A = X} .fst x)))
