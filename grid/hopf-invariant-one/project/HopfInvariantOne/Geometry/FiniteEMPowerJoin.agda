{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMPowerJoin where

-- A join resolution of an entire finite power gives a simultaneous
-- induction on the EM degree. Its cell parameters are finite powers
-- of the preceding EM space even when the path tuple is empty.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv using (funExtIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (curryIso)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.Properties using (module FinProdChar)
open import Cubical.Data.FinData.FinSet using (Fin≃Finℕ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedRetractFromIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomEquiv)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected; connected-type-≤)
open import HopfInvariantOne.Geometry.ColoredJoinSphereShift using (ordinary)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Cells
import HopfInvariantOne.Geometry.ColoredJoinFiniteStages as Stages
import HopfInvariantOne.Geometry.ColoredJoinProjection as Projection

Power : ℕ → ℕ → Type₀
Power n s = F.Fin s → EM ℤ/2 n

module Step (n k : ℕ) where
  B = Power (suc (suc n)) k
  pt : B
  pt _ = 0ₖ (suc (suc n))
  private
    connected : isConnected 2 B
    connected = isConnectedRetractFromIso 2 (equiv→Iso (Fin≃Finℕ {n = k}) (idEquiv _))
      (finite-product-connected 2 (λ _ → EM ℤ/2 (suc (suc n)))
        (λ _ → connected-type-≤ 2 (suc (suc (suc n))) (suc n , solveℕ!) (isConnectedEM {G' = ℤ/2} (suc (suc n)))))
    loops : (pt ≡ pt) ≃ Power (suc n) k
    loops = compEquiv (isoToEquiv (invIso funExtIso)) (equivΠCod (λ _ → invEquiv (EM≃ΩEM+1 {G = ℤ/2} (suc n))))
  module P = Cells.At B pt using (Total; chart)
  parameter : {m : ℕ} (s : ℕ) (u : Cells.Label m s) → P.Total u ≃ Power (suc n) (s · k)
  parameter s u = compEquiv (P.chart u) (compEquiv (equivΠCod (λ _ → loops))
    (compEquiv (isoToEquiv (invIso curryIso)) (equiv→ (FinProdChar.Equiv s k) (idEquiv _))))

  module With (previous : (j t : ℕ) → isFinSet (coHom t ℤ/2 (Power (suc n) j))) (d : ℕ) where
    private
      m = 2 + d
      module S = Stages.At B pt m d ℤ/2 using (module Assumptions)
      module J = Projection.At B pt 1 connected m using (Total; module Cohomology)
      cells : (s t : ℕ) → s + t ≤ suc d → (u : Cells.Label m s) → isFinSet (coHom t ℤ/2 (P.Total u))
      cells s t range u = EquivPresIsFinSet (coHomEquiv t (equivToIso (parameter s u)) .fst) (previous (s · k) t)
    finite : isFinSet (coHom d ℤ/2 B)
    finite = EquivPresIsFinSet (compEquiv (ordinary (J.Total m) ℤ/2 d .fst)
      (invEquiv (J.Cohomology.equivalence ℤ/2 d (0 , solveℕ!) .fst))) (S.Assumptions.finite cells m d (0 , refl))
