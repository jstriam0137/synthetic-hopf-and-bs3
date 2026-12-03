{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffWindowMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMTowerSix using (SixLayerRealization)
import HopfInvariantOne.Geometry.FiniteEMComparison as Compare
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as Natural
import HopfInvariantOne.Continuation.BelowCutoffRelativeTriple as Triple
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.MiddleFormMapAgreement as Agree

module At {X Y : Pointed₀} {A B C D E F A′ B′ C′ D′ E′ F′ : EMCoordinates}
  (s : SixLayerRealization X A B C D E F) (t : SixLayerRealization Y A′ B′ C′ D′ E′ F′)
  (u : X →∙ Y) (m : Compare.Comparison.TowerMap s t u) where
  private
    module S = SixLayerRealization.First s using (observations₀; observations₁; observations₂; observations₃; observations₄)
    module T = SixLayerRealization.First t using (observations₀; observations₁; observations₂; observations₃; observations₄)
    module M = Compare.Comparison.TowerMap {source = s} {target = t} {base-map = u} m
      using (on₁; on₂; on₃; on₄; on₅; square₀; square₁; square₂; square₃; square₄; early-map)
    module I = Triple.At S.observations₀ S.observations₁ S.observations₂
      T.observations₀ T.observations₁ T.observations₂ u M.on₁ M.on₂ M.on₃ (sym M.square₀) (sym M.square₁) (sym M.square₂) using (map)
    module O = Triple.At S.observations₂ S.observations₃ S.observations₄
      T.observations₂ T.observations₃ T.observations₄ M.on₂ M.on₃ M.on₄ M.on₅ (sym M.square₂) (sym M.square₃) (sym M.square₄) using (map)
    module N (n : ℕ) = Natural.IntoEarlyRealization {source = SixLayerRealization.earlyTower s} t M.early-map n
      using (source-map; target-map; sourceHomologyMap; targetHomologyMap)
  abstract
    source : (n : ℕ) → H.Induced.onHomologyHom (I.map (suc n)) ≡ N.sourceHomologyMap n
    source n = Agree.At.agree (I.map (suc n)) (N.source-map n) (λ _ → refl)
    target : (n : ℕ) → H.Induced.onHomologyHom (O.map n) ≡ N.targetHomologyMap n
    target n = Agree.At.agree (O.map n) (N.target-map n) (λ _ → refl)
