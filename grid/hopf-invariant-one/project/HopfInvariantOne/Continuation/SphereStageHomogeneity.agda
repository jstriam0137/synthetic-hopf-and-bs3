{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereStageHomogeneity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)

module At {X : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates} (tower : Realization X L₀ L₁ L₂ L₃ L₄) where
  private module T = Realization tower
  first : isHomogeneous (fiber∙ T.S₁.projection)
  first = stage-homogeneous {X = T.X₁} {L = L₁} T.observations₁

  second : isHomogeneous (fiber∙ T.S₂.projection)
  second = stage-homogeneous {X = T.X₂} {L = L₂} T.observations₂
