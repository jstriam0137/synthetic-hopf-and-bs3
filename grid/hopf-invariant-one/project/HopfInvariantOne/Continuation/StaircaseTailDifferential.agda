{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseTailDifferential where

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
import HopfInvariantOne.Continuation.LayerDifferentialTailNaturality as Fun
import HopfInvariantOne.Continuation.WedgeTailCohomologyCoordinate as TailCoord
import HopfInvariantOne.Geometry.WedgeEquivalence as WE
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.StaircaseTailInclusion as Geom

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  private module V = Layers.Construction grid using (module V; equivalence; WedgeLayers)
  private module D = V.V using (Cell; step)
  module With (R : AbGroup ℓ) (d n i j : ℕ) where
    private
      module P = Geom.At.Tail grid n i j using (Tail; Whole; enter)
      module P′ = Geom.At.Tail grid (suc n) i j using (Whole; enter)
      module Nat = Fun.At (D.step (suc (suc n)) i j) (D.step (suc n) i j) (D.step (suc n) (suc i) j) (D.step n (suc i) j) R d using (module Across)
      module B = Complex.Differential (D.step (suc (suc n)) i j) (D.step (suc n) i j) R d using (differential; module Geometric)
      module T = Complex.Differential (D.step (suc n) (suc i) j) (D.step n (suc i) j) R d using (differential; module Geometric)
      bdy = B.Geometric.layer-differential
      small = T.Geometric.layer-differential
      natural : (z : typ P.Tail) → bdy .fst (P.enter .fst z) ≡ suspFun∙ (P′.enter .fst) .fst (small .fst z)
      natural (Cubical.HITs.Pushout.Base.inl tt) = refl
      natural (inr _) = refl
      natural (push _ _) = refl
    abstract
      differential : (z : coHomRed d R P′.Whole) → coHomFun∙ (suc d) P.enter (B.differential .fst z)
        ≡ T.differential .fst (coHomFun∙ d P′.enter z)
      differential = Nat.Across.differential P.enter P′.enter natural
