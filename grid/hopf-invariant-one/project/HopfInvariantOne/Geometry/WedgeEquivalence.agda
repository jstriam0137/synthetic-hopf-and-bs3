{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.WedgeEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)

right : ∀ {ℓ} (A : Pointed ℓ) {B C : Pointed ℓ}
  → B ≃∙ C → (A ⋁∙ₗ B) ≃∙ (A ⋁∙ₗ C)
right A {B} {C} e = isoToEquiv
  (pushoutIso (λ (_ : Unit) → pt A) (λ (_ : Unit) → pt B)
    (λ (_ : Unit) → pt A) (λ (_ : Unit) → pt C)
    (idEquiv _) (idEquiv _) (e .fst) refl (funExt λ _ → e .snd)) , refl
