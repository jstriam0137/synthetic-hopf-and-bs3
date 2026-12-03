{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleInductiveBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc; ≤-reflexive; zero-<suc)
open import Cubical.Data.FinSet.Base using (isPropIsFinSet)
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model
import HopfInvariantOne.Geometry.AdmissibleDegreeZeroRank as Zero
import HopfInvariantOne.Geometry.EMAdmissibleMaskIndependence as Mask
import HopfInvariantOne.Geometry.EMAdmissibleProjectiveBase as Initial
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Data
import HopfInvariantOne.Geometry.EMAdmissibleAllDegrees as Upper
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as Finite

module At (D : ℕ) where
  Previous : ℕ → Type₀
  Previous k = Data.At.Previous k D
  Independent : ℕ → Type₀
  Independent k = ∀ t (le : t ≤ D) → Mask.At.In.G.independent k D t le
  abstract
    step : (k : ℕ) → Previous k → Independent (suc k) → Previous (suc k)
    step k prior mono = Mask.At.From.previous (suc k) D mono (λ t le → Upper.From.bound k D prior t (≤-suc le))
  basis : ((k : ℕ) → Independent (suc k)) → (k : ℕ) → Previous k
  basis ind zero = Initial.At.previous D
  basis ind (suc k) = step k (basis ind k) (ind k)
