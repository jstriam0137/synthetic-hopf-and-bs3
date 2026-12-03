{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedModTwoExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; _+ₕ∙_; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST

abstract
  doubles : (n : ℕ) (X : Pointed₀) (x : coHomRed n ℤ/2 X) → _+ₕ∙_ {n = n} {G = ℤ/2} {A = X} x x ≡ 0ₕ∙ n {G = ℤ/2} {A = X}
  doubles n X = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) (funExt λ x → +ₖ≡id-ℤ/2 n (f .fst x)))
