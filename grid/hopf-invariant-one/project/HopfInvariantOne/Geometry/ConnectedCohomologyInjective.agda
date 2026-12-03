{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ConnectedCohomologyInjective where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isPropΠ; isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT

-- Equality of cohomology classes needs one less connectivity than surjectivity.
module At {A B : Pointed₀} (G : AbGroup ℓ-zero) (d : ℕ) (f : A →∙ B) (conn : isConnectedFun (suc d) (f .fst)) where
  private
    extend : (g h : B →∙ EM∙ G d) → (g ∘∙ f) ≡ (h ∘∙ f) → g ≡ h
    extend g h equal = →∙Homogeneous≡ (isHomogeneousEM d) (funExt (Iso.inv e (λ a i → equal i .fst a)))
      where
      e = elim.isIsoPrecompose (f .fst) (suc d)
        (λ b → (g .fst b ≡ h .fst b) , isOfHLevelPath' (suc d) (hLevelEM G d) _ _) conn
  abstract
    faithful : (x y : coHomRed d G B) → coHomFun∙ d f x ≡ coHomFun∙ d f y → x ≡ y
    faithful = ST.elim2 (λ x y → isProp→isSet (isPropΠ λ _ → ST.squash₂ x y)) λ g h p →
      PT.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (extend g h q)) (Iso.fun ST.PathIdTrunc₀Iso p)
