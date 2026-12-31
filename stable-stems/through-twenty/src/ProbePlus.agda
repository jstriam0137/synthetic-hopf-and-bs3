{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePlus where

-- The extra equation kills the integral Bockstein of Q. In its
-- fibre Q has a specified integral lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
import ProbeFifthShift
import SphereReductionDomain
import IntegralReductionFibre
import MappedFibreProjection

module Top = SphereReductionDomain.At 62
module Out = SphereReductionDomain.At 63
module Bockstein = IntegralReductionFibre.At 61

open import SuspendedProjectiveClass using (K)

module LiftAlong (β : K 63 →∙ Out.Z) (e : Top.Z ≃∙ fiber∙ β)
    (reads : T.∥ MappedFibreProjection.At.j {X = K 63} β e ≡ Top.s ∥₁)
    {Y : Pointed₀} (q : Y →∙ K 63) where
  Z = fiber∙ (β ∘∙ q)
  p : Z →∙ Y
  p = fst , refl
  private
    extension : Σ[ u ∈ (Z →∙ Top.Z) ] MappedFibreProjection.At.j {X = Z} β e ∘∙ u ≡ q ∘∙ p
    extension = MappedFibreProjection.At.factors β e (q ∘∙ p)
      (constantPointed≡ _ (funExt λ y → snd y))

  abstract
    chosen : Z →∙ Top.Z
    chosen = fst extension

    reduced : ∣ Top.s ∘∙ chosen ∣₂ ≡ ∣ q ∘∙ p ∣₂
    reduced = T.rec (squash₂ _ _) (λ w → cong ∣_∣₂
      (cong (_∘∙ chosen) (sym w) ∙ snd extension)) reads

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbeFifthShift.On c e public using (U; p₀; to-G; Q; reads)
  βQ : U →∙ Out.Z
  βQ = Bockstein.β ∘∙ Q
  U⁺ = fiber∙ βQ
  d : U⁺ →∙ U
  d = fst , refl
  project : U⁺ →∙ G
  project = to-G ∘∙ d

  open LiftAlong Bockstein.β Bockstein.e Bockstein.reads Q public
    using () renaming (chosen to Q⁺lift; reduced to Q⁺reads)
