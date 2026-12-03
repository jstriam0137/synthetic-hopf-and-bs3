{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.MappedStaircaseCorner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FiniteSphericalStaircaseSecondary as Native
import HopfInvariantOne.Geometry.LongIntervalComparisonSquares as Paste
import HopfInvariantOne.Continuation.NativeReducedSquare as Reduced

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private module N = Native.At X Y f g i j using (source)
  module R = Reduced.At X Y f g i j using (C; module Along)
  module To {Z : Pointed₀} {p : R.C 0 →∙ Z} (U : TowerSix ℓ-zero) (φ : TowerSixMap (N.source Z p) U) where
    private
      module T = TowerSix U using (i₁; i₂; i₃; i₄)
      module M = TowerSixMap φ using (on₁; on₃; on₅)
      module S = Paste.At {C = N.source Z p} {U = U} φ using (lower; upper)
    module Corner = R.Along (T.i₁ ∘∙ T.i₂) (T.i₃ ∘∙ T.i₄) M.on₁ M.on₃ M.on₅
      (sym S.lower) (sym S.upper) using (middle; top; corner; module L)
