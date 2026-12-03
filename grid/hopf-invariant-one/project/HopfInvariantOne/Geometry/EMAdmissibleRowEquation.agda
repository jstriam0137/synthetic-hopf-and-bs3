{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleRowEquation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.FinSet.Base using (isFinSet; card)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Prior
import HopfInvariantOne.Geometry.EMAdmissibleJoinRowRank as Native
import HopfInvariantOne.Geometry.ColoredJoinPageRowDegree as Row
import HopfInvariantOne.Serre.AdmissibleCobarRowBudget as Budget

abstract
  row : (k D d : ℕ) (inside : d ≤ suc D) (prior : Prior.At.Previous k D) (m q t : ℕ)
    (room : suc (suc q) < m) (within : t ≤ D)
    (finite : isFinSet (Row.At.native (EM ℤ/2 (suc (suc k))) (0ₖ (suc (suc k))) m q t)) →
    card (_ , finite) ≡ Budget.At.normalized-size k D d inside q t
  row k D d inside prior m q t room within finite =
    Native.At.From.row-cardinality k D prior m q t room within finite
