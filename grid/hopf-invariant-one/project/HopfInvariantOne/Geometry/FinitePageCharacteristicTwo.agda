{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FinitePageCharacteristicTwo where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coord
import HopfInvariantOne.Geometry.ShiftedTowerWindow as W

private
  module F = AbGroupStr (ℤ/2 .snd)
  self : ∀ (z : ℤ/2 .fst) → F.- z ≡ z
  self = ℤ/2-elim refl refl

module Stage {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) (n : ℕ) where
  private
    module M = AbGroupStr (πAb n (fiber∙ (EM.Stage.projection {X = X} {L = L} obs)) .snd)
    e = Coord.RelativeCoordinates.relative-equivalence {X = X} {L = L} obs n
  abstract
    inverse : ∀ x → M.- x ≡ x
    inverse x = sym (retEq (e .fst) (M.- x))
      ∙ cong (invEq (e .fst)) (IsGroupHom.presinv (e .snd) x ∙ funExt (λ j → funExt λ d → self (e .fst .fst x j d)))
      ∙ retEq (e .fst) x

module Target {X₀ : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EM.EMCoordinates}
  (U : EM.Realization X₀ L₀ L₁ L₂ L₃ L₄) (n : ℕ) where
  private
    module R = EM.Realization U using (tower; observations₃)
    module T = W.Window.Differential.TH R.tower n using (class; classHom; cycle≡; Cycles; module Zg; module Hg)
  abstract
    inverse : (x : T.Cycles .fst) → T.Hg.- T.class x ≡ T.class x
    inverse x = sym (IsGroupHom.presinv (T.classHom .snd) x)
      ∙ cong T.class (T.cycle≡ (Stage.inverse {L = L₃} R.observations₃ (suc n) (x .fst)))
