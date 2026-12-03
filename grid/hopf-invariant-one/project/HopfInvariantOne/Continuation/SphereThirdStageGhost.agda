{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereThirdStageGhost where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six

module At (b w : ℕ) (room : w ≤ suc b)
  {X : Pointed₀} (tower : Stages.Window.Tower (suc b) w room 6 X) where
  private
    module S = Six.Window.Selected (suc b) w room tower
    module R = SixLayerRealization S.actual
    module L = Stages.Window.Layer {base = suc b} {w = w} {room = room} (tower .snd .snd .snd .fst)

  kills : (t : ℕ) → suc t ≤ w →
    Kills R.First.S₃.projection (2 + (2 + (2 + (b + t))))
  kills t inside = subst (Kills R.First.S₃.projection) (+-suc (5 + b) t)
    (L.kills (suc t) inside)
