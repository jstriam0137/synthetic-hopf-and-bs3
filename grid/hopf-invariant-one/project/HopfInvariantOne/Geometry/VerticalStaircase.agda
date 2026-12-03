{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.VerticalStaircase where

-- A recursive downward map on the actual staircase spaces. This choice
-- follows the vertical arrow at each first vertex and recurses on the
-- remaining tail. The terminal two-arm map is the original local step.
-- This is a separately specified tower; equality to Staircase.step is
-- not assumed. Its successor layer splitting is an actual equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module Construction {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module S = Stair.Construction grid

  module Next (n i j : ℕ)
    (tail-step : S.Stair (suc n) (suc i) j →∙ S.Stair n (suc i) j)
    (tail-first : tail-step ∘∙ S.first (suc n) (suc i) j
      ≡ S.first n (suc i) j ∘∙ v (suc i) (n + j)) =
    Split.Construction
      (h i (suc (suc (n + j))))
      (h i (suc (n + j)))
      (S.first n (suc i) j ∘∙ v (suc i) (n + j))
      (v (suc i) (suc (n + j)))
      (v i (suc (n + j)))
      tail-step (S.first (suc n) (suc i) j)
      (sym (square i (suc (n + j)))) tail-first

  mutual
    step : (n i j : ℕ) → S.Stair (suc n) i j →∙ S.Stair n i j
    step zero i j = S.step zero i j
    step (suc n) i j = Next.M.M.map n i j
      (step n (suc i) j) (step-first n (suc i) j)

    step-first : (n i j : ℕ)
      → step n i j ∘∙ S.first (suc n) i j
        ≡ S.first n i j ∘∙ v i (n + j)
    step-first zero i j = S.step-first zero i j
    step-first (suc n) i j = Next.M.M.map-left n i j
      (step n (suc i) j) (step-first n (suc i) j)

  step-tail : (n i j : ℕ)
    → step (suc n) i j ∘∙ S.tail (suc n) i j
      ≡ S.tail n i j ∘∙ step n (suc i) j
  step-tail n i j = Next.M.M.map-right n i j
    (step n (suc i) j) (step-first n (suc i) j)

  -- The comparison is a full cocone path, including the source glue cube.
  step-glue : (n i j : ℕ)
    → S.JoinNatural.restrict (suc n) i j (S.Stair (suc n) i j)
        (step (suc n) i j)
      ≡ Next.M.M.cocone n i j (step n (suc i) j) (step-first n (suc i) j)
  step-glue n i j = Next.M.M.map-glue n i j
    (step n (suc i) j) (step-first n (suc i) j)

  local-relative : (i j : ℕ)
    → cofib∙ (v (suc i) j .fst) →∙ cofib∙ (v i j .fst)
  local-relative i j = Cof.cofiber-map∙
    (v (suc i) j .fst) (v i j .fst)
    (h i (suc j) .fst) (h i j .fst) (λ x k → square i j k .fst x)

  Cell : ℕ → ℕ → Pointed ℓ
  Cell i j = cofib∙ (local-relative i j .fst)

  successor-layer : (n i j : ℕ)
    → cofib∙ (step (suc n) i j .fst)
      ≃∙ (Cell i (suc (n + j)) ⋁∙ₗ cofib∙ (step n (suc i) j .fst))
  successor-layer n i j = Next.equivalence n i j
    (step n (suc i) j) (step-first n (suc i) j)
