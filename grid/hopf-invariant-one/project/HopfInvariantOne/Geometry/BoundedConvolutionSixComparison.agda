{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedConvolutionSixComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ; ≤-refl; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.ConvolutionSixLayerLift as Lift

private
  pred-bound : (n : ℕ) → predℕ n ≤ n
  pred-bound zero = ≤-refl
  pred-bound (suc n) = ≤-sucℕ

module Window (base w : ℕ) (room : w ≤ base) where
  -- The six-stage tower starts in sphere dimension 7 + base. Each
  -- successive upper bound drops by one, independently of the stage data.
  upper : ℕ → ℕ
  upper zero = (7 + base) + w
  upper (suc s) = predℕ (upper s)
  descending : (s : ℕ) → upper (suc s) ≤ upper s
  descending s = pred-bound (upper s)
  private module T = Stages.Window base w room using (Layer; Tower)
  module Coordinates {h : ℕ} {X : Pointed₀} (stage : T.Layer h X) where
    private module L = T.Layer stage using (L; a; offset; degree; within)
    bound : (j : Fin (EMCoordinates.count L.L)) → EMCoordinates.degree L.L j ≤ L.a + w
    bound j = subst (_≤ L.a + w) (L.degree j) (≤-+ˡ {k = L.a} (L.within j))
  module Source (C : ℕ → Pointed₀) (step : (s : ℕ) → C (suc s) →∙ C s) where
    private module L = Lift.At C step upper descending using (module E; module From)
    module Target {X : Pointed₀} (tower : T.Tower 6 X) (φ₀ : C 0 →∙ X) where
      private module U = Six.Window.Selected base w room tower using (actual)
      module Exact (base-onto : L.E.W.BaseSurjective) (aug : L.E.W.AugmentationExact) (higher : L.E.W.HigherExact) where
        private module A = L.From base-onto aug higher U.actual φ₀ using (Whole; comparison)
        abstract
          comparison : PT.∥ A.Whole ∥₁
          comparison = A.comparison (Coordinates.bound (tower .fst)) (Coordinates.bound (tower .snd .fst))
            (Coordinates.bound (tower .snd .snd .fst)) (Coordinates.bound (tower .snd .snd .snd .fst))
            (Coordinates.bound (tower .snd .snd .snd .snd .fst)) (Coordinates.bound (tower .snd .snd .snd .snd .snd .fst))
