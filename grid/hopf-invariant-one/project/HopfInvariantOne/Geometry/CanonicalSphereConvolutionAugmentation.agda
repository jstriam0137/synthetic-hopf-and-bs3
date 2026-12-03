{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.VerticalConvolutionSphereAugmentation as Aug
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.StageCohomologyInduction as Ind

-- Constant continuation after stage six permits natural-number indexing.
-- All six supplied projections and their actual homotopy fibers are retained.
module Factor (b w : ℕ) (room : w ≤ b) where
  private
    module S = Sphere.Window.At b w room 5 using (X; first; module I)
    module T = Stages.Window b w room using (Tower)
  Continuation = T.Tower 5 S.I.S.next
  module On (tail : Continuation) where
    private
      module U = Six.Window.Selected b w room (S.first , tail) using (actual)
      module R = Real.SixLayerRealization U.actual using (X₁; X₂; X₃; X₄; X₅; X₆; module First; module S₅)
    X : ℕ → Pointed₀
    X 0 = S.X
    X 1 = R.X₁
    X 2 = R.X₂
    X 3 = R.X₃
    X 4 = R.X₄
    X 5 = R.X₅
    X (suc (suc (suc (suc (suc (suc n)))))) = R.X₆
    step : (i : ℕ) → X (suc i) →∙ X i
    step 0 = R.First.S₀.projection
    step 1 = R.First.S₁.projection
    step 2 = R.First.S₂.projection
    step 3 = R.First.S₃.projection
    step 4 = R.First.S₄.projection
    step 5 = R.S₅.projection
    step (suc (suc (suc (suc (suc (suc n)))))) = idfun∙ R.X₆

module At (b c w : ℕ) (room : w ≤ b) (room' : w ≤ c)
  (first : Factor.Continuation b w room) (second : Factor.Continuation c w room') where
  private
    module F = Factor.On b w room first using (X; step)
    module G = Factor.On c w room' second using (X; step)
    module A = Aug.At (4 + b) (4 + c) using (step; augmentation)
  module C = Smash.Construction F.X G.X F.step G.step using (diagonal; layerMap)
  -- At filtration zero VerticalStaircase.step is DEFINED as Staircase.step.
  -- This pointed equality is only asserted here, on the original sphere heads.
  first-arrow : C.layerMap 0 ≡ A.step
  first-arrow = refl
  abstract
    onto : (d : ℕ) → isSurjective (Exact.Exact.quotient-pullback (C.layerMap 0) ℤ/2 d)
    onto d = A.augmentation d
  module Window (upper : ℕ → ℕ) (desc : (s : ℕ) → upper (suc s) ≤ upper s) where
    private module I = Ind.ModTwo.W C.diagonal C.layerMap 5 upper desc using (BaseSurjective)
    base-surjective : I.BaseSurjective
    base-surjective d bound = onto d
