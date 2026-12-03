{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteJoinLoopPowerBound where

-- Finiteness of the actual path-parameter layers follows from ordinary
-- bounded Künneth columns for the preceding Eilenberg–Mac Lane space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; pred-≤-pred)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as C

module At (n m D : ℕ) where
  Y = EM ℤ/2 n
  B = EM ℤ/2 (suc n)
  module P = L.At B (0ₖ (suc n)) using (Total; chart)
  module Powers = C.At Y using (Power; empty-power; module From)
  parameter : (s : ℕ) (u : L.Label m s) → P.Total u ≃ Powers.Power s
  parameter s u = compEquiv (P.chart u) (equivΠCod (λ _ → invEquiv (EM≃ΩEM+1 {G = ℤ/2} n)))

  transfer : ((s t : ℕ) → t ≤ D → isFinSet (coHom t ℤ/2 (Powers.Power s))) →
    (s t : ℕ) → s + t ≤ suc D → (u : L.Label m s) → isFinSet (coHom t ℤ/2 (P.Total u))
  transfer available zero t range u = EquivPresIsFinSet (coHomEquiv t (equivToIso (parameter 0 u)) .fst)
    (Powers.empty-power t)
  transfer available (suc s) t range u = EquivPresIsFinSet (coHomEquiv t (equivToIso (parameter (suc s) u)) .fst)
    (available (suc s) t (≤-trans (s , refl) (pred-≤-pred range)))

  coefficients : ((t : ℕ) → t ≤ D → C.Columns Y t) → (s t : ℕ) → s + t ≤ suc D →
    (u : L.Label m s) → isFinSet (coHom t ℤ/2 (P.Total u))
  coefficients basis = transfer (Powers.From.finite D basis)
