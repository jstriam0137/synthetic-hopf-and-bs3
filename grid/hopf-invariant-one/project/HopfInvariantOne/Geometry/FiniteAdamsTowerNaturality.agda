{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsTowerNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMComparison as Comparison
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as Natural
import HopfInvariantOne.Geometry.AdamsLayerLowerRestriction as Lower

Below : EMCoordinates → ℕ → Type₀
Below L d = (j : Fin (EMCoordinates.count L)) → EMCoordinates.degree L j ≤ d

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer; Tower)
  private module R = Lower.Window base w room using (module At)
  module Layer {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private module F = T.Layer layer using (a; module S)
    kills : (L : EMCoordinates) → Below L (F.a + w) → Comparison.RestrictionsZero F.S.projection L
    kills L bound j v = R.At.kills layer (EMCoordinates.degree L j) (bound j) ST.∣ v ∣₂
  module Into {X Y : Pointed₀} (tower : T.Tower 6 X) {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
    (target : SixLayerRealization Y L₀ L₁ L₂ L₃ L₄ L₅) (base-map : X →∙ Y) where
    private
      module W = Six.Window.Selected base w room tower using (actual)
      module L = SixLayerRealization target using (earlyTower; lateTower)
    module C = Comparison.Comparison W.actual target base-map using (TowerMap; StagewiseZero; merely-tower-map)
    record Bounds : Type₀ where
      field
        bound₀ : Below L₀ ((7 + base) + w)
        bound₁ : Below L₁ ((6 + base) + w)
        bound₂ : Below L₂ ((5 + base) + w)
        bound₃ : Below L₃ ((4 + base) + w)
        bound₄ : Below L₄ ((3 + base) + w)
        bound₅ : Below L₅ ((2 + base) + w)
    module Bounded (b : Bounds) where
      private
        z : C.StagewiseZero
        C.StagewiseZero.zero₀ z = Layer.kills (tower .fst) L₀ (Bounds.bound₀ b)
        C.StagewiseZero.zero₁ z = Layer.kills (tower .snd .fst) L₁ (Bounds.bound₁ b)
        C.StagewiseZero.zero₂ z = Layer.kills (tower .snd .snd .fst) L₂ (Bounds.bound₂ b)
        C.StagewiseZero.zero₃ z = Layer.kills (tower .snd .snd .snd .fst) L₃ (Bounds.bound₃ b)
        C.StagewiseZero.zero₄ z = Layer.kills (tower .snd .snd .snd .snd .fst) L₄ (Bounds.bound₄ b)
        C.StagewiseZero.zero₅ z = Layer.kills (tower .snd .snd .snd .snd .snd .fst) L₅ (Bounds.bound₅ b)
      abstract
        compare : PT.∥ C.TowerMap ∥₁
        compare = C.merely-tower-map z
    module On (m : C.TowerMap) (n : ℕ) where
      private module M = C.TowerMap m using (early-map; late-map)
      module Early = Natural.IntoEarlyRealization target M.early-map n using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
      module Late = Natural.IntoLateRealization target M.late-map n using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
