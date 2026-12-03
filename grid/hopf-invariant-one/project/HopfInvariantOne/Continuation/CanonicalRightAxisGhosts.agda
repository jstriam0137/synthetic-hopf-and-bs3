{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalRightAxisGhosts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Continuation.RightAxisTower as Axis
import HopfInvariantOne.Continuation.SphereAxisGhost as Suspend

-- Only the first two reader rows are required on the right axis.
-- The third vanishing bound is one degree below its ordinary row.
module At (b c w : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    u = suc b + (7 + suc c)
    module F = Canonical.Factor.On (suc b) w fits s
    module G = Canonical.Factor.On (suc c) w fits′ t
    module T = Tower.Window.At (suc c) w fits′ 5
    module R = Stages.Window (suc c) w fits′
    module L₀ = R.Layer T.first
    module L₁ = R.Layer (t .fst)
    module L₂ = R.Layer (t .snd .fst)
    module X = Axis.At F.X G.X F.step G.step 0 0
    fit : (n r : ℕ) → P + ((n + suc c) + r) ≡ n + (u + r)
    fit n r = solveℕ!
  first : (r : ℕ) → r ≤ w → Kills (X.axis 1) (6 + (u + r))
  first r bound = subst (Kills (X.axis 1)) (fit 6 r)
    (Suspend.At.kills (G.step 1) P ((6 + suc c) + r) (L₁.kills r bound))
  next : (r : ℕ) → r ≤ w → Kills (X.axis 2) (5 + (u + r))
  next r bound = subst (Kills (X.axis 2)) (fit 5 r)
    (Suspend.At.kills (G.step 2) P ((5 + suc c) + r) (L₂.kills r bound))
  previous : (r : ℕ) → r ≤ w → Kills (X.axis 0) (6 + (u + r))
  previous r bound = subst (Kills (X.axis 0)) (fit 6 r)
    (Suspend.At.kills (G.step 0) P ((6 + suc c) + r) (L₀.kills-preceding r bound))
