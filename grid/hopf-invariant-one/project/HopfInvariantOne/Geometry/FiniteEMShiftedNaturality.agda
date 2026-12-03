{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMShiftedNaturality where

-- Every displayed finite EM tower is built from actual fiber inclusions.
-- Their relative fibers are canonically pointed equivalent to loop
-- spaces; hence the precise homogeneity needed by the unlooped boundary
-- square is constructed here and is not an extra comparison hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.FiniteEMTowerSix
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FiberSequence as Sequence
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.ShiftedTowerNaturality as Shifted

private
  variable
    ℓ : Level

fiber-inclusion-homogeneous : {X Y : Pointed ℓ} (q : X →∙ Y)
  → isHomogeneous (fiber∙ (Fiber.projection q))
fiber-inclusion-homogeneous {Y = Y} q = subst isHomogeneous
  (sym (ua∙ (equivalence .fst) (equivalence .snd)))
  (isHomogeneousPath (typ Y) refl)
  where
  equivalence = Sequence.FiberSequence.canonical-fiber-equivalence q

stage-homogeneous : {X : Pointed₀} {L : EMCoordinates}
  (observations : Observations X L)
  → isHomogeneous (fiber∙ (Stage.projection observations))
stage-homogeneous observations = fiber-inclusion-homogeneous (Stage.q observations)

realization-homogeneous : {X₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ : EMCoordinates}
  (target : Realization X₀ L₀ L₁ L₂ L₃ L₄)
  → Shifted.HomogeneousLayers (Realization.tower target)
realization-homogeneous target .Shifted.HomogeneousLayers.homogeneous₀ =
  stage-homogeneous (Realization.observations₀ target)
realization-homogeneous target .Shifted.HomogeneousLayers.homogeneous₁ =
  stage-homogeneous (Realization.observations₁ target)
realization-homogeneous target .Shifted.HomogeneousLayers.homogeneous₂ =
  stage-homogeneous (Realization.observations₂ target)
realization-homogeneous target .Shifted.HomogeneousLayers.homogeneous₃ =
  stage-homogeneous (Realization.observations₃ target)
realization-homogeneous target .Shifted.HomogeneousLayers.homogeneous₄ =
  stage-homogeneous (Realization.observations₄ target)

late-homogeneous : {X₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
  (target : SixLayerRealization X₀ L₀ L₁ L₂ L₃ L₄ L₅)
  → Shifted.HomogeneousLayers (SixLayerRealization.lateTower target)
late-homogeneous target .Shifted.HomogeneousLayers.homogeneous₀ =
  stage-homogeneous (Realization.observations₁ (SixLayerRealization.firstFive target))
late-homogeneous target .Shifted.HomogeneousLayers.homogeneous₁ =
  stage-homogeneous (Realization.observations₂ (SixLayerRealization.firstFive target))
late-homogeneous target .Shifted.HomogeneousLayers.homogeneous₂ =
  stage-homogeneous (Realization.observations₃ (SixLayerRealization.firstFive target))
late-homogeneous target .Shifted.HomogeneousLayers.homogeneous₃ =
  stage-homogeneous (Realization.observations₄ (SixLayerRealization.firstFive target))
late-homogeneous target .Shifted.HomogeneousLayers.homogeneous₄ =
  stage-homogeneous (SixLayerRealization.observations₅ target)

-- The only comparison data is an actual map of pointed towers, with
-- its specified full pointed squares.  The source tower may be arbitrary.
module IntoRealization {source : TowerSix ℓ-zero} {X₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ : EMCoordinates}
  (target : Realization X₀ L₀ L₁ L₂ L₃ L₄)
  (morphism : TowerSixMap source (Realization.tower target)) (n : ℕ) where
  module Natural = Shifted.Naturality morphism (realization-homogeneous target) n
  open Natural public using
    (source-map; target-map; window-map; sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)

module IntoEarlyRealization {source : TowerSix ℓ-zero} {X₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
  (target : SixLayerRealization X₀ L₀ L₁ L₂ L₃ L₄ L₅)
  (morphism : TowerSixMap source (SixLayerRealization.earlyTower target)) (n : ℕ) where
  module Natural = IntoRealization (SixLayerRealization.firstFive target) morphism n
  open Natural public using
    (source-map; target-map; window-map; sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)

module IntoLateRealization {source : TowerSix ℓ-zero} {X₀ : Pointed₀}
  {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
  (target : SixLayerRealization X₀ L₀ L₁ L₂ L₃ L₄ L₅)
  (morphism : TowerSixMap source (SixLayerRealization.lateTower target)) (n : ℕ) where
  module Natural = Shifted.Naturality morphism (late-homogeneous target) n
  open Natural public using
    (source-map; target-map; window-map; sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
