{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module OddGeometryClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.Client using (K; Projection; AtOne)
open import StemSeven.Stable using (stabilize)
open import BS3Seventh using (projection; σ; module Calculation)
open import BS3OctonionicExtension using (extension-test)
open import BS3LoopClass public using (stable; loop-projection; pointed-comparison)
open import HigherLoopFive using (module CP; incl; line)
open import HigherLoopSuspension using (iterate)
open import MixedCellTest public using (cell-test; coordinate; Vanishes; decide)
import SyntheticGeometry.BS3.CayleyPlane as Plane
import LineCalibration as L
import StableFiveLift as Five
import OddTraceClient as Trace
import OctonionicDiamonds as Diamond
open import OctonionicSquares using (Survives)

-- This version of the projective comparison can use the loop
-- associator throughout. It retains the required degree on the line.
module For (h : Projection) where
  private module A = Plane.OctonionicAttachment h
  private module V = L.On.Via h A.Plane A.line
  LineLift : ℕ → Type₀
  LineLift n = Σ[ g ∈ (CP.HP 5 → typ (Ω V.loops)) ]
    ((x : CP.HP 1) → g (incl x) ≡ iterate V.loops n (V.entry (fst line x)))

module Loop = For loop-projection

abstract
  at-five : (n : ℕ) → ¬ n mod 5 ≡ 0 → Loop.LineLift n → Survives 48
  at-five n nz f p = T.rec isProp⊥
    (λ q → Five.detects n nz (subst (λ h → For.LineLift h n) (sym q) f) p)
    pointed-comparison

  at-three : ¬ Diamond.On.Test 80 → Survives 80
  at-three reject p = T.rec isProp⊥ reject (fst Trace.at-three
    (invEq (extension-test 80) (fst (BS3Seventh.extension-criterion 80) p)))

  -- Neither premise is discharged by the comparison of projections.
  sufficient : ¬ Diamond.On.Test 80 →
    (n : ℕ) → ¬ n mod 5 ≡ 0 → Loop.LineLift n → AtOne K σ
  sufficient reject n nz f = Calculation.at-projection (at-three reject , at-five n nz f)

  transfer : AtOne K (stabilize loop-projection) → AtOne K σ
  transfer = subst (AtOne K) (sym stable)
