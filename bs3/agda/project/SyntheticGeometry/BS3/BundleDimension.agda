{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.BundleDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹)
open import Cubical.HITs.Pushout.Base using (Pushout)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.DimensionFibrations as DF
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.PlaneDimension using (plane-dimension)

private
  variable
    ℓB ℓP : Level

-- The fiber chart is only merely available. Dimension is a proposition,
-- so it descends from those local equivalences without a choice of charts.
mere-circle-dimension : {B : Type ℓB}
  → PT.∥ B ≃ S¹ ∥₁ → D.Dimension ℓP 1 B
mere-circle-dimension = PT.rec DF.dimension-proposition
  (λ e → D.along-equiv (invEquiv e) D.circle)

plane-circle-total-dimension : (B : Plane → Type ℓB)
  → ((b : Plane) → PT.∥ B b ≃ S¹ ∥₁)
  → D.Dimension ℓP 3 (Σ Plane B)
plane-circle-total-dimension B charts = DF.sigma-dimension 2 1
  (plane-dimension _) (λ b → mere-circle-dimension (charts b))

-- This applies to the winding overlap once its actual three bundles and
-- maps are supplied. The bounds do not assert any chart calibration.
circle-bundle-overlap-dimension : (B₀ B₁ B₂ : Plane → Type ℓB)
  → ((b : Plane) → PT.∥ B₀ b ≃ S¹ ∥₁)
  → ((b : Plane) → PT.∥ B₁ b ≃ S¹ ∥₁)
  → ((b : Plane) → PT.∥ B₂ b ≃ S¹ ∥₁)
  → (l : Σ Plane B₀ → Σ Plane B₁)
  → (r : Σ Plane B₀ → Σ Plane B₂)
  → D.Dimension ℓP 4 (Pushout l r)
circle-bundle-overlap-dimension B₀ B₁ B₂ c₀ c₁ c₂ l r =
  D.pushout 3 l r (plane-circle-total-dimension B₀ c₀)
    (D.weaken (plane-circle-total-dimension B₁ c₁))
    (D.weaken (plane-circle-total-dimension B₂ c₂))
