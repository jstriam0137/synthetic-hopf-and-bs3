{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PinnedShiftedDifferentialSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import HopfInvariantOne.Geometry.TowerSecondaryWindow as Pin
import HopfInvariantOne.Geometry.PinnedShiftedTowerComparison as Compare
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H

module At (tower : Pin.TowerSix ℓ-zero) (n : ℕ) where
  private module T = Pin.TowerSix tower using (i₁; i₂; i₃; i₄)
  private module P = Pin.Window tower n using (source; geometric-d₂)
  private module S = Shift.Window tower n using (geometric-d₂)
  module From (a : Compare.Agreement T.i₁ (2 + n)) (b : Compare.Agreement T.i₂ (suc n))
    (c : Compare.Agreement T.i₃ (suc n)) (d : Compare.Agreement T.i₄ n) where
    module E = Compare.Window.From tower n a b c d using (source; target)
    private module N = Compare.Window.From.D tower n a b c d using (d2-naturality-hom)
    point : (x : H.Construction.Homology P.source .fst) → E.target .fst .fst (P.geometric-d₂ .fst x) ≡ S.geometric-d₂ .fst (E.source .fst .fst x)
    point x = cong (λ f → f .fst x) N.d2-naturality-hom
