{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentGeometricVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Continuation.AdjacentExtVanishing as Ext
import HopfInvariantOne.Continuation.AdjacentFiniteSecondPage as Finite

module At (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X) (m : ℕ) where
    t = 3 · CF.twoPower (suc m)
    private module P = Finite.At.On b w room range tower using (Page; module In)
    abstract
      vanishes : t ≤ w → isContr (P.Page (suc b + t) .fst)
      vanishes within = P.In.by-injection t within (Ext.At.vanishes m)
      regraded : (n : ℕ) → suc b + t ≡ n → t ≤ w → isContr (P.Page n .fst)
      regraded n eq within = subst (λ q → isContr (P.Page q .fst)) eq (vanishes within)
    module Differential (n : ℕ) (degree : suc b + t ≡ n) (within : t ≤ w) where
      private
        module S = Six.Window.Selected (suc b) w room tower using (actual)
        module R = Real.SixLayerRealization S.actual using (lateTower)
        module W = Shift.Window R.lateTower n using (geometric-d₂; module Differential)
        module D = W.Differential
      zero : (x : D.SH.Homology .fst) → W.geometric-d₂ .fst x ≡ D.TH.Hg.0g
      zero x = cong (W.geometric-d₂ .fst) (isContr→isProp (regraded n degree within) x D.SH.Hg.0g)
        ∙ IsGroupHom.pres1 (W.geometric-d₂ .snd)
