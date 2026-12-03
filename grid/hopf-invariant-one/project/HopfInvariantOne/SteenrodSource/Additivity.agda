{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.Additivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.Order2
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CoefficientTrivialization
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.BasicLaws

open PlusBis

open import HopfInvariantOne.SteenrodSource.AdditiveMaps

open import HopfInvariantOne.SteenrodSource.BelowTop

open import HopfInvariantOne.SteenrodSource.CupSquare using (cup-square-additive)

open import HopfInvariantOne.SteenrodSource.TopAdditivity

Sq-additive : (n i : ℕ) (p : i ≤ n) (x y : EM ℤ/2 n)
  → Sq n i p (x +ₖ y) ≡ Sq n i p x +ₖ Sq n i p y
Sq-additive n i p = bounded-cases n
  (λ j q → (x y : EM ℤ/2 n)
    → Sq n j q (x +ₖ y) ≡ Sq n j q x +ₖ Sq n j q y)
  (λ j q below → Sq-additive-below-top n j below q)
  (Sq-additive-top n) i p

SqH-additive : ∀ {ℓ} {A : Type ℓ} (n i : ℕ) (p : i ≤ n)
  (u v : coHom n ℤ/2 A)
  → SqH n i p (u +ₕ v) ≡ SqH n i p u +ₕ SqH n i p v
SqH-additive n i p = ST.elim2 (λ _ _ → isSetPathImplicit)
  (λ f g → cong ∣_∣₂ (funExt λ x → Sq-additive n i p (f x) (g x)))

SqH-hom : ∀ {ℓ} {A : Type ℓ} (n i : ℕ) → i ≤ n
  → AbGroupHom (coHomGr n ℤ/2 A) (coHomGr (i +' n) ℤ/2 A)
SqH-hom n i p = SqH n i p , makeIsGroupHom (SqH-additive n i p)
