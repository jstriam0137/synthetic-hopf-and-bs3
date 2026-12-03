{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.VerticalStaircaseLayers where

-- A genuine finite wedge equivalence for every layer of the recursively
-- specified vertical staircase. Each summand is the double cofiber of
-- the original grid square at the corresponding diagonal vertex.
-- Projection glue and connecting-map components are further obligations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
import HopfInvariantOne.Geometry.WedgeEquivalence as Wedge

module Construction {ℓ : Level} (grid : Stair.Grid ℓ) where
  module V = Vertical.Construction grid

  WedgeLayers : ℕ → ℕ → ℕ → Pointed ℓ
  WedgeLayers zero i j = V.Cell i j
  WedgeLayers (suc n) i j = V.Cell i (suc (n + j)) ⋁∙ₗ WedgeLayers n (suc i) j

  equivalence : (n i j : ℕ)
    → cofib∙ (V.step n i j .fst) ≃∙ WedgeLayers n i j
  equivalence zero i j = Local.Construction.equivalence grid i j
  equivalence (suc n) i j = compEquiv∙ (V.successor-layer n i j)
    (Wedge.right (V.Cell i (suc (n + j))) (equivalence n (suc i) j))
