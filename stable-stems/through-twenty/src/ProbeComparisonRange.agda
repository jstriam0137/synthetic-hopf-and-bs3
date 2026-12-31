{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonRange where

-- The first possible class of the comparison fibre lies in degree 45.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr; isConnectedSusp)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import AdamsTerms using (H)
open import TowerProbe using (G; module L)
open import ProbeComparisonProduct using (_∧c_; below)
import ProbeComparisonColumns
import TowerProbeFibres as Q
import TowerProbeEquations as E
import TowerProbeComparison as W

abstract
  fibre : {X Y : Pointed₀} (f : X →∙ Y) → isConnected 46 (typ X) → isConnected 47 (typ Y) →
    isConnected 46 (typ (fiber∙ f))
  fibre {X} {Y} f x y = connected-sigma 46 x (λ u → isConnectedPath 46 y (fst f u) (pt Y))

  pair : (n : ℕ) → isConnected (n + 3) (typ (L.U n))
  pair zero = isConnectedKn 1 ∧c isConnectedKn 1
  pair (suc n) = isConnectedSusp (n + 3) (pair n)

  source : isConnected 42 (typ G)
  source = isConnectedSubtr 42 4 (pair 43 ∧c
    (isConnectedSubtr 46 6 (isConnectedEM 51) ∧c isConnectedSubtr 46 3 (isConnectedEM 48)))

  first : isConnected 46 (typ Q.V′)
  first = fibre Q.f (isConnectedSubtr 46 6 (isConnectedEM 51))
    (isConnectedSubtr 47 16 (isConnectedEM 62) ∧c isConnectedSubtr 47 17 (isConnectedKn 62))

  stage : isConnected 46 (typ Q.U₀)
  stage = pair 43 ∧c (first ∧c isConnectedSubtr 46 3 (isConnectedEM 48))

  right : isConnected 47 (typ E.target)
  right = isConnectedSubtr 47 9 (isConnectedKn 54) ∧c
    (isConnectedSubtr 47 18 (isConnectedEM 64) ∧c isConnectedSubtr 47 18 (isConnectedEM 64))

  integral : isConnected 42 (typ W.I.Z)
  integral = isConnectedSubtr 42 6 (isConnectedKn 46)

module On (c : G →∙ E.I.Z) where
  private module A = E.From c using (U; f; to-G)
  private module B = W.From A.U A.to-G using (D; V; f)
  abstract
    base : isConnected 42 (typ A.U)
    base = isConnectedSubtr 42 4 (fibre A.f stage right)

    middle : isConnected 46 (typ B.D)
    middle = fibre A.f stage right ∧c isConnectedSubtr 46 2 (isConnectedKn 46)

    full : isConnected 46 (typ B.V)
    full = fibre B.f middle (isConnectedSubtr 47 5 ProbeComparisonColumns.connected)

    connected : isConnected 42 (typ B.V)
    connected = isConnectedSubtr 42 4 full

    gap44 : (x : fst (H B.V 44)) → x ≡ 0ₕ∙ 44
    gap44 = below B.V 44 full
