{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReducedExternalCupSymmetry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀comm→∙; ⋀→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul-comm)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup

module At (X Y : Pointed₀) (n m : ℕ) where
  swap : X ⋀∙ Y →∙ Y ⋀∙ X
  swap = ⋀comm→∙
  abstract
    cross : (x : coHomRed n ℤ/2 X) (y : coHomRed m ℤ/2 Y) →
      reduced-degree-map (+-comm n m) (Cup.At.cross X Y n m x y) ≡
      coHomFun∙ (m + n) swap (Cup.At.cross Y X m n y x)
    cross = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → cong ST.∣_∣₂
      (⋀→∙Homogeneous≡ (isHomogeneousEM (m + n)) λ x y → fromPathP (mul-comm n m (f .fst x) (g .fst y)))
