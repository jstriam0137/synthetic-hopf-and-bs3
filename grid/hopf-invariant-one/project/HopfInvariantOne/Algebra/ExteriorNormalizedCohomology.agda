{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedCohomology where

-- Positive cohomology of the actual normalized bar linear-Hom complex
-- is computed by the actual repeated-generator exterior resolution.
-- The comparison uses the proved normalized contraction. This is an
-- additive cohomology equivalence; multiplication and the May complex
-- are identified in subsequent theorems, not assumed here.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.ExteriorNormalizedResolution as Normal
import HopfInvariantOne.Algebra.ExteriorFiniteCohomology as Finite
import HopfInvariantOne.Algebra.ResolutionDualCohomology as Dual

module Construction (n : ℕ) where
  private
    module N = Normal.Construction n
    module F = Finite.Construction n
    module C = Dual.Construction N.R N.K N.K N.augmented-complex
    module Comparison = F.AnySplitFreeResolution N.Index N.complex N.splitting

  Cohomology : ℕ → AbGroup ℓ-zero
  Cohomology = C.Cohomology

  equivalence : (q : ℕ) → AbGroupEquiv (Cohomology q) (F.Values q)
  equivalence = Comparison.cohomology-equivalence
