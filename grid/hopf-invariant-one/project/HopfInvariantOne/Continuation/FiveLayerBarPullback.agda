{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FiveLayerBarPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.ConvolutionAugmentedLayerMap as Aug
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.BarRowsPullback as Pull

module Target (Y : TowerSix ℓ-zero) where
  private module T = TowerSix Y
  space : ℕ → Pointed₀
  space 0 = T.X₀
  space 1 = T.X₁
  space 2 = T.X₂
  space 3 = T.X₃
  space 4 = T.X₄
  space (suc (suc (suc (suc (suc n))))) = T.X₅
  arrow : (s : ℕ) → space (suc s) →∙ space s
  arrow 0 = T.i₀
  arrow 1 = T.i₁
  arrow 2 = T.i₂
  arrow 3 = T.i₃
  arrow 4 = T.i₄
  arrow (suc (suc (suc (suc (suc n))))) = idfun∙ T.X₅

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s) where
  early : TowerSix ℓ-zero
  early = record { X₀ = X 0 ; X₁ = X 1 ; X₂ = X 2 ; X₃ = X 3 ; X₄ = X 4 ; X₅ = X 5 ;
    i₀ = i 0 ; i₁ = i 1 ; i₂ = i 2 ; i₃ = i 3 ; i₄ = i 4 }
  module Into (Y : TowerSix ℓ-zero) (m : TowerSixMap early Y) (range : Grading.Cutoffs) (w : ℕ) where
    private
      module T = TowerSix Y
      module M = TowerSixMap m
      module N = Aug.Window m
      module T′ = Target Y
    module P = Pull.At X T′.space i T′.arrow range w
    module A₀ = Cof.Construction (i 0) T.i₀ M.on₁ M.on₀ (sym M.square₀)
    module A₁ = Cof.Construction (i 1) T.i₁ M.on₂ M.on₁ (sym M.square₁)
    module A₂ = Cof.Construction (i 2) T.i₂ M.on₃ M.on₂ (sym M.square₂)
    module A₃ = Cof.Construction (i 3) T.i₃ M.on₄ M.on₃ (sym M.square₃)
    module A₄ = Cof.Construction (i 4) T.i₄ M.on₅ M.on₄ (sym M.square₄)
    maps : P.Past 4 A₄.map
    maps = A₃.map , N.Fourth.chain , A₂.map , N.Third.chain ,
      A₁.map , N.Second.chain , A₀.map , N.First.chain , tt
