{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberRadialRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.ColoredJoinSphereShift using (pull)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

module At {A R N X : Pointed₀} (G : AbGroup ℓ-zero) (d : ℕ) (n : N ≃∙ X) (e : A ≃∙ R)
  (local : R →∙ N) (cell : A →∙ X) (named : ≃∙map n ∘∙ (local ∘∙ ≃∙map e) ≡ cell)
  (H : Type₀) (radial : H → coHomRed d G R) (scalar : coHomRed d G X → H)
  (on-cell : (y : coHomRed d G X) → radial (scalar y) ≡ coHomFun∙ d (≃∙map n ∘∙ local) y) where
  abstract
    actual : (y : coHomRed d G X) → coHomFun∙ d (≃∙map e) (radial (scalar y)) ≡ coHomFun∙ d cell y
    actual y = cong (coHomFun∙ d (≃∙map e)) (on-cell y)
      ∙ Functor.compose G d (≃∙map e) (≃∙map n ∘∙ local) y
      ∙ cong (λ h → coHomFun∙ d h y) (∘∙-assoc (≃∙map n) local (≃∙map e) ∙ named)

    resolve : (inject : (x y : H) → radial x ≡ radial y → x ≡ y) (y : coHomRed d G X) (x : H)
      → coHomFun∙ d cell y ≡ coHomFun∙ d (≃∙map e) (radial x) → scalar y ≡ x
    resolve inject y x p = inject (scalar y) x (isoFunInjective (equivToIso (pull G d e .fst))
      (radial (scalar y)) (radial x) (actual y ∙ p))
