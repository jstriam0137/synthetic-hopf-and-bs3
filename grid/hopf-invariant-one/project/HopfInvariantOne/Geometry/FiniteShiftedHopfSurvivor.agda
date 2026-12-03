{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteShiftedHopfSurvivor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.HSpaceFirstLineWitness as Hopf
import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degrees
import HopfInvariantOne.Geometry.FiniteCanonicalHopfSurvivor as Finite
import HopfInvariantOne.Geometry.ShiftedSquareWitnessPage as Square
import HopfInvariantOne.Geometry.TowerSecondaryWindow as Tower
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift

module Read (tower : Tower.TowerSix ℓ-zero) (k : ℕ) where
  module Q = Shift.Window tower k using (geometric-d₂; module Differential)
  Survivor = Σ[ x ∈ Q.Differential.SH.Homology .fst ] (¬ (x ≡ Q.Differential.SH.Hg.0g)) × (Q.geometric-d₂ .fst x ≡ Q.Differential.TH.Hg.0g)

module At (n extra w : ℕ) (hs : HSpace (S₊∙ (suc n))) (covers : 2 + n ≤ w) (room : w ≤ (3 + extra) + suc n) where
  private
    r = 5 + extra
    module D = Degrees.Parameters n r using (k; p; above; bound)
    module HopfMap = Hopf.HopfMap n hs r using (chosen)
    module P = Square.At D.k D.p (suc n) D.above D.bound (HopfMap.chosen .fst) using (module In)
    module S = Finite.At n extra w hs covers room using (Continuation; module Actual)
  module Actual (tail : S.Continuation) where
    module F = S.Actual tail using (second-kills; module Tower)
    private module T = Tower.TowerSix F.Tower.earlyTower using (i₁; i₂; i₃; i₄)
    survivor : PT.∥ Read.Survivor F.Tower.earlyTower D.p ∥₁
    survivor = P.In.survivor T.i₁ T.i₂ T.i₃ T.i₄ F.second-kills (HopfMap.chosen .snd)
