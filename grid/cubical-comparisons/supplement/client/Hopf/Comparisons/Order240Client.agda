{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Comparisons.Order240Client where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import HopfStable.QuaternionicOrder using (HasExactOrder)
import HopfStable.StableTowers as Towers
import Hopf.Comparisons.FiniteTupleExports as E
import Hopf.Comparisons.FiniteOrder240 as F

suspended : F.Order240Inputs → HasExactOrder F.H 240 E.Octonions.suspended
suspended = F.suspendedOrder

stable : F.Order240Inputs → (k : ℕ) →
  HasExactOrder (Towers.Octonionic.Stage k) 240
    (Towers.Octonionic.Class.class E.Octonions.suspended k)
stable = F.stableOrder
