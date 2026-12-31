{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseBockstein where

-- Fix the comparison of the integral Bockstein and Sq¹ by
-- restriction along the universal integral reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import SteenrodOnClasses using (first-word)
import CoefficientPullback
import PointwiseFibreReduction
import PointwiseReduction
import BinaryEqualityChoice
import SphereReductionDomain
import IntegralFirstSquare
open ST using (∣_∣₂)

module I = SphereReductionDomain.At 54
private module J = SphereReductionDomain.At 53
module E = IntegralFirstSquare.Degree 52
private
  module A = At (K 54) using (module R)
  module B = BinaryEqualityChoice.Along 54 J.s (CoefficientPullback.At.equivalence 52) using (choose)
  ι : fst (H (K 54) 54)
  ι = ∣ idfun∙ (K 54) ∣₂
  abstract
    reads : ∣ I.s ∘∙ E.β ∣₂ ≡ ∣ Sq⁺∙ 54 1 ∣₂
    reads = E.reads ∙ A.R.faithful 55 _ _
      (first-word {X = K 54} {n = 54} ι ∙ sym (A.R.square 54 1 ι))
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)

    restrict : (I.s ∘∙ E.β) ∘∙ J.s ≡ Sq⁺∙ 54 1 ∘∙ J.s
    restrict = ∘∙-assoc I.s E.β J.s
      ∙ cong (I.s ∘∙_) (PointwiseFibreReduction.At.null 52)
      ∙ constantPointed≡ _ (funExt λ _ → snd I.s)
      ∙ sym (PointwiseReduction.At.reduction 53)

abstract
  comparison : I.s ∘∙ E.β ≡ Sq⁺∙ 54 1
  comparison = B.choose _ _ (Iso.fun ST.PathIdTrunc₀Iso reads) restrict
