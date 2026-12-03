{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMAdmissibleUpper where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _^_; ·-identityʳ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-reflexive; zero-<suc)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinProjection as Projection
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
import HopfInvariantOne.Geometry.FiniteEMPowerCohomology as Finite
import HopfInvariantOne.Geometry.FiniteJoinLoopPowerBound as Transfer
import HopfInvariantOne.Geometry.CohomologyDisjointPointNaturality as Detect
open import HopfInvariantOne.Geometry.ColoredJoinSphereShift using (ordinary)
import HopfInvariantOne.Geometry.AdmissibleJoinInteriorProduct as Interior
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model

-- In total degree d the join with d+2 colors detects cohomology and
-- every relevant positive row is interior. All parameter groups are finite.
module At (k D n : ℕ) (inside : suc n ≤ suc D) where
  d = suc n
  m = suc (suc d)
  B = EM ℤ/2 (suc (suc k))
  b₀ : B
  b₀ = 0ₖ (suc (suc k))
  private
    conn : isConnected 2 B
    conn = isConnectedSubtr' (suc k) 2 (isConnectedEM {G' = ℤ/2} (suc (suc k)))
    parameters : ∀ s t → s + t ≤ suc d → (u : P.Label m s) → isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u))
    parameters = Transfer.At.transfer (suc k) m d (λ s t _ → Finite.powers k s t)
    detects : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)
    detects = Detect.At.detects ℤ/2 d fst (Projection.At.Cohomology.equivalence B b₀ 1 conn m ℤ/2 d
      (≤-reflexive (sym (·-identityʳ m))) .fst .snd)
    module I = Interior.At B b₀ m k D n inside ≤-refl parameters detects using (Comparison; upper)
    target = Join.At.With.base-finite B b₀ m n ℤ/2 parameters detects
  Comparison : Type₀
  Comparison = I.Comparison
  upper : Comparison → card (_ , Finite.single (suc k) d) ≤ 2 ^ Model.At.rank (2 + k) d zero-<suc
  upper rows = subst (_≤ 2 ^ Model.At.rank (2 + k) d zero-<suc)
    (cardEquiv (_ , target) (_ , Finite.single (suc k) d) PT.∣ ordinary B ℤ/2 d .fst ∣₁) (I.upper rows)
