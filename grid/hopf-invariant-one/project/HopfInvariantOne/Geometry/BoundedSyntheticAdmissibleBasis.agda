{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedSyntheticAdmissibleBasis where

-- Degreewise marked coordinates.  The leading projective observations
-- prove independence, while the actual join induction gives the upper bound.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import HopfInvariantOne.Geometry.EMAdmissibleInductiveBasis as Induction
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Geometry.EMAdmissibleProjectiveIndependence as Projective

abstract
  basis : (k D : ℕ) → Chart.At.Previous k D
  basis k D = Induction.At.basis D (λ j t le → Projective.independent (suc j) D t le) k
