{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StaircaseTailInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inr to later)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Continuation.WedgeTailCohomologyCoordinate as TailCoord
import HopfInvariantOne.Geometry.WedgeEquivalence as WE
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.SplitTailCofiberInclusion as Split

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  private module V = Layers.Construction grid
  private module D = V.V
  private module S = D.S
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module Tail (n i j : ℕ) = Split.At (h i (suc (suc (n + j)))) (h i (suc (n + j)))
    (S.first n (suc i) j ∘∙ v (suc i) (n + j)) (v (suc i) (suc (n + j))) (v i (suc (n + j)))
    (D.step n (suc i) j) (S.first (suc n) (suc i) j)
    (sym (square i (suc (n + j)))) (D.step-first n (suc i) j)

  module On (n i j : ℕ) where
    module P = Tail n i j
    module P′ = Tail (suc n) i j
    child = V.WedgeLayers n (suc i) j
    child-e = V.equivalence n (suc i) j
    full = V.equivalence (suc n) i j
    head = D.Cell i (suc (n + j))
    abstract
      forward : (z : typ P.Tail) → ≃∙map full .fst (P.enter .fst z) ≡ inr (≃∙map child-e .fst z)
      forward z = cong (WE.right head child-e .fst .fst) (P.reads z)
