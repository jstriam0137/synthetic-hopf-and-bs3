{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalSquareProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SmashCupCartan as Map
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)

module At (A B : Pointed₀) where
  private
    K : ℕ → Pointed₀
    K = EM∙ ℤ/2
  pair : (n m k : ℕ) (p : K n ⋀∙ K m →∙ K k) → coHomRed n ℤ/2 A → coHomRed m ℤ/2 B → coHomRed k ℤ/2 (A ⋀∙ B)
  pair n m k p = ST.rec2 ST.squash₂ λ f g → ST.∣ p ∘∙ (f ⋀→∙ g) ∣₂
  cross : (n m : ℕ) → coHomRed n ℤ/2 A → coHomRed m ℤ/2 B → coHomRed (n + m) ℤ/2 (A ⋀∙ B)
  cross n m = pair n m (n + m) (Map.cup n m)
  abstract
    external-Cartan : (n m i : ℕ) (u : coHomRed n ℤ/2 A) (v : coHomRed m ℤ/2 B) →
      SqRed⁺ (n + m) i (cross n m u v) ≡ pair n m ((n + m) + i) (Map.Operation.sum n m i (suc i)) u v
    external-Cartan n m i = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → cong ST.∣_∣₂
      (sym (∘∙-assoc (Sq⁺∙ (n + m) i) (Map.cup n m) (f ⋀→∙ g))
       ∙ cong (_∘∙ (f ⋀→∙ g)) (Map.Operation.cartan n m i))

module Pullback {A A′ B B′ : Pointed₀} (a : A′ →∙ A) (b : B′ →∙ B) where
  natural : (n m : ℕ) (u : coHomRed n ℤ/2 A) (v : coHomRed m ℤ/2 B) →
    coHomFun∙ (n + m) (a ⋀→∙ b) (At.cross A B n m u v)
      ≡ At.cross A′ B′ n m (coHomFun∙ n a u) (coHomFun∙ m b v)
  natural n m = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → cong ST.∣_∣₂
    (∘∙-assoc (Map.cup n m) (f ⋀→∙ g) (a ⋀→∙ b)
      ∙ cong (Map.cup n m ∘∙_) (sym (⋀→∙-comp a f b g)))
