{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalCutoffBarRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Unit using (tt)
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Cut
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.RestrictedBarTowerPullback as Pull

-- Fix the precise six pointed squares furnished by the ordinary cutoff
-- arm. Its cohomological direction is from the auxiliary to the wide row.
module At (b w v : ℕ) (room : w ≤ b) (narrow : v ≤ w) (range : G.Cutoffs) where
  private
    module C = Cut.At b w v room narrow using (Source; Target; module Given)
    module L = Sphere.Window.At b w room 5 using (first; X)
    module N = Sphere.Window.At b v (≤-trans narrow room) 5 using (first)
    module P = Pull.Window b w v room narrow range using (Map)
  module On (wide : C.Source) (aux : C.Target) where
    private module A = C.Given wide aux using (Fixed; module R)
    module With (fixed : A.Fixed) where
      private
        module M = A.R.TowerMap (fixed .fst) using (on₁; on₂; on₃; on₄; on₅; on₆; square₀; square₁; square₂; square₃; square₄; square₅)
      map : P.Map 6 (L.first , wide) (N.first , aux) (idfun∙ L.X)
      map = M.on₁ , sym M.square₀ , M.on₂ , sym M.square₁ , M.on₃ , sym M.square₂ ,
        M.on₄ , sym M.square₃ , M.on₅ , sym M.square₄ , M.on₆ , sym M.square₅ , tt
