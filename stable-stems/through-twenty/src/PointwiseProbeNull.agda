{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseProbeNull where

-- The ninth equation on the fixed probe has a chosen track.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import SuspendedProjectiveClass using (K)
open import TowerProbeEquations using (module I)
open import ChosenProbe using (c; reads)
open import PointwiseAdem using (add)
open import PointwiseProbeInput using (aux; H; formula)
open import PointwiseRight using (R)
import PointwiseFibreReduction
import PointwiseReduction
import ProbePlus

module P = ProbePlus.On c reads
open P using (U⁺; d; project; Q)

private
  module A = PointwiseFibreReduction.At 61 using (module Along; module I)
  module B = A.Along (Q ∘∙ d) (constantPointed≡ _ (funExt λ y → snd y)) using (integral; reduces)

  abstract
    first : Sq⁺∙ 63 1 ∘∙ (Q ∘∙ d) ≡ const∙ _ _
    first = cong (Sq⁺∙ 63 1 ∘∙_) (sym B.reduces)
      ∙ sym (∘∙-assoc (Sq⁺∙ 63 1) A.I.s B.integral)
      ∙ cong (_∘∙ B.integral) (PointwiseReduction.At.reduction 62)
      ∙ constantPointed≡ _ refl

    integral : (z : typ U⁺) → R (H (fst project z)) ≡ 0ₖ 64
    integral z = cong R
      (cong (fst I.s) (cong fst (snd (fst z))) ∙ snd I.s)
      ∙ cong (Sq⁺ 58 6) (Sq⁺-zero 55 3) ∙ Sq⁺-zero 58 6

input : U⁺ →∙ K 60
input = aux ∘∙ project

abstract
  ninth : Sq⁺∙ 60 4 ∘∙ input ≡ const∙ _ _
  ninth = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
    (funExt λ z → formula (fst project z)
      ∙ cong₂ (add 64) (integral z) (λ i → fst (first i) z)
      ∙ rUnitₖ 64 _)
