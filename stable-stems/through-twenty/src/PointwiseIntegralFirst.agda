{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseIntegralFirst where

-- A comparison before passing to cohomology. The two parameters
-- describing the degree reindexing specialize to refl at numerals.
open import Cubical.Data.Nat using (ℕ; suc; _+_)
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

module Degree (k : ℕ) where
  n = 2 + k
  private module I = SphereReductionDomain.At n using (s)
  private module R = SphereReductionDomain.At (suc k)
  private module E = IntegralFirstSquare.Degree k using (reads; β)
  private module A = At (K n) using (module R)
  private module B = BinaryEqualityChoice.Along n R.s (CoefficientPullback.At.equivalence k)
  ι : fst (H (K n) n)
  ι = ∣ idfun∙ (K n) ∣₂
  module For (p : n + 1 ≡ suc n) (u : K n →∙ K (suc n))
      (e : PathP (λ i → K n →∙ K (p i)) (Sq⁺∙ n 1) u) where
    private
      abstract
        reads : ∣ I.s ∘∙ E.β ∣₂ ≡ ∣ u ∣₂
        reads = E.reads ∙ A.R.faithful (suc n) _ _
          (first-word {X = K n} {n = n} ι ∙ sym (A.R.square n 1 ι)
            ∙ λ i → fst (A.R.embed (p i)) ∣ e i ∘∙ idfun∙ (K n) ∣₂)
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc n)) refl)

        restrict : (I.s ∘∙ E.β) ∘∙ R.s ≡ u ∘∙ R.s
        restrict = ∘∙-assoc I.s E.β R.s
          ∙ cong (I.s ∘∙_) (PointwiseFibreReduction.At.null k)
          ∙ constantPointed≡ _ (funExt λ _ → snd I.s)
          ∙ sym (transport (λ i → e i ∘∙ R.s ≡ const∙ _ _)
              (PointwiseReduction.At.reduction (suc k)))
    abstract
      comparison : I.s ∘∙ E.β ≡ u
      comparison = B.choose _ _ (Iso.fun ST.PathIdTrunc₀Iso reads) restrict
