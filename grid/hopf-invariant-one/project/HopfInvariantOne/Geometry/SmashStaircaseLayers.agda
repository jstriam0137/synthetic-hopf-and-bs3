{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashStaircaseLayers where

-- Each layer of the actual recursively defined vertical smash staircase
-- is equivalent to the finite wedge of the smashes of its two original
-- tower layers. Both quotient orders use the specified grid square.
-- Global projection and incident connecting formulas remain separate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Geometry.WedgeCongruence as Wedge
import HopfInvariantOne.Geometry.SmashPushoutProduct as Product

module Construction {ℓ : Level} (F G : ℕ → Pointed ℓ)
  (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where

  grid = Smash.smashGrid F G f g
  module V = Vertical.Construction grid
  module L = Layers.Construction grid

  Cell : ℕ → ℕ → Pointed ℓ
  Cell i j = cofib∙ (f i .fst) ⋀∙ cofib∙ (g j .fst)

  cell-equivalence : (i j : ℕ) → V.Cell i j ≃∙ Cell i j
  cell-equivalence i j = Product.Construction.vertical-first (f i) (g j)

  SmashLayers : ℕ → ℕ → ℕ → Pointed ℓ
  SmashLayers zero i j = Cell i j
  SmashLayers (suc n) i j = Cell i (suc (n + j)) ⋁∙ₗ SmashLayers n (suc i) j

  cellwise-equivalence : (n i j : ℕ) → L.WedgeLayers n i j ≃∙ SmashLayers n i j
  cellwise-equivalence zero i j = cell-equivalence i j
  cellwise-equivalence (suc n) i j = Wedge.Construction.equivalence
    (cell-equivalence i (suc (n + j))) (cellwise-equivalence n (suc i) j)

  equivalence : (n i j : ℕ) → cofib∙ (V.step n i j .fst) ≃∙ SmashLayers n i j
  equivalence n i j = compEquiv∙ (L.equivalence n i j) (cellwise-equivalence n i j)
