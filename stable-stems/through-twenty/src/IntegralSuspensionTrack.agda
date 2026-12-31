{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralSuspensionTrack where

-- Keep the actual comparison homotopy through every suspension,
-- including its dependence on the chosen integral representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import SuspendedProjectiveClass using (K)
import ProbeSuspensionTracks
import ReductionSuspension
import SuspendedUniversalClass
import SphereReductionDomain

reduce : (n : ℕ) → coHomK-ptd n →∙ K n
reduce zero = const∙ _ _
reduce (suc n) = SphereReductionDomain.At.s n

private
  step : {X : Pointed₀} (n : ℕ) → 2 ≤ n →
    (X →∙ coHomK-ptd n) → Susp∙ (typ X) →∙ coHomK-ptd (suc n)
  step zero p = Empty.rec (¬-<-zero p)
  step 1 p = Empty.rec (¬-<-zero (pred-≤-pred p))
  step (suc (suc n)) p = ReductionSuspension.At.raise n

  abstract
    reads : {X : Pointed₀} (n : ℕ) (p : 2 ≤ n) (u : X →∙ coHomK-ptd n) →
      reduce (suc n) ∘∙ step n p u ≡ cup-suspend n (reduce n ∘∙ u)
    reads zero p u = Empty.rec (¬-<-zero p)
    reads 1 p u = Empty.rec (¬-<-zero (pred-≤-pred p))
    reads (suc (suc n)) p u = ReductionSuspension.At.reads n u

module From (B : Pointed₀) (n : ℕ) (p : 2 ≤ n) (u : B →∙ coHomK-ptd n) where
  module L = SuspendedUniversalClass.From B

  private
    le : (k : ℕ) → 2 ≤ k + n
    le zero = p
    le (suc k) = ≤-suc (le k)

  abstract
    raise : (k : ℕ) → L.U k →∙ coHomK-ptd (k + n)
    raise zero = u
    raise (suc k) = step (k + n) (le k) (raise k)

    agrees : (k : ℕ) → reduce (k + n) ∘∙ raise k ≡ ProbeSuspensionTracks.At.w B n (reduce n ∘∙ u) k
    agrees zero = refl
    agrees (suc k) = reads (k + n) (le k) (raise k)
      ∙ cong (cup-suspend (k + n)) (agrees k)
