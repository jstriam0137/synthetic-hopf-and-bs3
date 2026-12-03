{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedSquareDetectionTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CupSuspensionEquivalence as Bounded
import HopfInvariantOne.Geometry.SuspendedSqWitness as Det
import HopfInvariantOne.Geometry.SteenrodConnecting as Ext
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-bounded; square-output-degree)

module At (X : Pointed₀) (n i : ℕ) (p : i ≤ n) where
  private e = square-output-degree n i
  abstract
    commutes : (x : coHomRed n ℤ/2 X) → Ext.SqRed⁺ {A = X} n i x
      ≡ Iso.fun (Det.degree-iso X e) (Bounded.SqRed {A = X} n i p x)
    commutes = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM (n + i)) (funExt λ a → Sq⁺-bounded n i p (f .fst a)))

    detects : (w : Det.Witness X n i p) → ¬ (Ext.SqRed⁺ {A = X} n i (w .fst) ≡ 0ₕ∙ (n + i))
    detects w null = w .snd (isoFunInjective (Det.degree-iso X e) _ _
      (sym (commutes (w .fst)) ∙ null ∙ sym (Det.degree-zero X e)))
