{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17FiniteLayerRange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.FiniteEMCohomologyRange as Range
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five

-- For a sphere of dimension N = k+2, every chosen dyadic coordinate
-- has degree at least N. The geometric cohomology comparison therefore
-- works through 2N−2, which includes N+17 whenever N≥19.
module At (k : ℕ) where
  module F = Five.At (suc k)
  private module I = Sphere.Initial (suc k)
  N = suc (suc k)

  connected-first : isConnected N (typ I.S.next)
  connected-first = Conn.StageConnectivity.next-connected I.observations N
    (Conn.connected-type-≤ N (suc N) (≤-suc ≤-refl) (sphereConnected N))
    (λ _ → ≤-refl)

  degree-bound : (j : Fin 5) → N ≤ EM.EMCoordinates.degree F.L j
  degree-bound j = by-degree (Five.shift j)
    where
    -- Keep degree arithmetic symbolic in the coordinate.
    by-degree : (t : ℕ) → N ≤ suc k + suc t
    by-degree t = t , solveℕ!

  module On (r : F.Stage.R.RealizationData) where
    module Comparison = Range.Layer (r .fst) k connected-first degree-bound
    open Comparison public using (equivalence; squares-coordinatewise)

    connected-second : isConnected N (typ (EM.Stage.next (r .fst)))
    connected-second = Conn.StageConnectivity.next-connected (r .fst) N connected-first degree-bound
