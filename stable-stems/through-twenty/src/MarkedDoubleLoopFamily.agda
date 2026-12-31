{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedDoubleLoopFamily where

-- The two freely variable columns used for the marked comparison.
-- The degree-47 class has an integral lift and the degree-51 class
-- is arbitrary.  On the marking sphere the double suspension is ν's
-- first Adams observation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import MarkedAdjointBoundary using (suspend)
open import MarkedSecondLayer using (K; O; L)
open import MarkedHighNull public using (Z; B; i; pair)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
import SphereReductionDomain
import MarkedNuTrack
import MarkedFirstLetter as First
import DoubleLoopComparison as Double
open ST using (∣_∣₂)

module I = SphereReductionDomain.At 46

χ : (j : ℕ) → B →∙ K (Double.d j)
χ 2 = I.s ∘∙ (fst , refl)
χ 3 = snd , refl
χ _ = const∙ _ _

module Axis = Double.From B χ
open Axis public using (v)

private
  module S = Suspension ℤ/2
  abstract
    next : {A D : Pointed₀} (d : ℕ) (u : D →∙ K d) (a : A →∙ D) →
      ¬ (∣ u ∘∙ a ∣₂ ≡ 0ₕ∙ d) → ¬ (∣ cup-suspend d u ∘∙ suspend a ∣₂ ≡ 0ₕ∙ (suc d))
    next {A} d u a live p = live (S.up-injective d {A = A}
      (sym (S.up-natural d a ∣ u ∣₂)
        ∙ cong (coHomFun∙ (suc d) (suspend a)) (sym (cup-suspension-standard d ∣ u ∣₂))
        ∙ p ∙ sym (IsGroupHom.pres1 (snd (S.up d {A = A})))))

    bottom : ¬ (∣ χ 2 ∘∙ i ∣₂ ≡ 0ₕ∙ 47)
    bottom p = Read.Sphere.fundamental-nonzero 45 (sym I.reads
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 47) refl) ∙ p)

abstract
  marked : First.Hit (v ∘∙ suspend (suspend i))
  marked p = next 48 (Axis.u 2) (suspend i) (next 47 (χ 2) i bottom)
    (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 49) refl) ∙ p)

module Given {X : Pointed₀} (q : X →∙ Double.L)
  (p : fiber∙ q →∙ L) (o : fiber∙ p →∙ O) where
  open MarkedNuTrack.Along q v p o public

  abstract
    exists : (ν : S₊∙ 49 →∙ X) → First.Hit (q ∘∙ ν) → T.∥ Test ν ∥₁
    exists ν = First.same (v ∘∙ suspend (suspend i)) (q ∘∙ ν) marked
