{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedSquareNaturality where

-- Naturality on the actual reduced cohomology types, for the actual
-- imported synthetic square operations used by this project.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (SqRed)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (Sq∙)

open PlusBis

SqRed-natural : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Pointed ℓ'}
  (n i : ℕ) (p : i ≤ n) (f : A →∙ B) (x : coHomRed n ℤ/2 B)
  → coHomFun∙ (i +' n) f (SqRed n i p x)
    ≡ SqRed n i p (coHomFun∙ n f x)
SqRed-natural n i p f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ h → cong ST.∣_∣₂ (∘∙-assoc (Sq∙ n i p) h f))
