{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.EMLoopEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_≃∙_; invEquiv∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM≃ΩEM+1; EM→ΩEM+1-0ₖ)

standard-loop-equivalence : (n : ℕ)
  → EM∙ ℤ/2 n ≃∙ Ω (EM∙ ℤ/2 (suc n))
standard-loop-equivalence n = EM≃ΩEM+1 n , EM→ΩEM+1-0ₖ n

inverse-loop : (d : ℕ) → Ω (EM∙ ℤ/2 (suc d)) ≃∙ EM∙ ℤ/2 d
inverse-loop d = invEquiv∙ (standard-loop-equivalence d)
