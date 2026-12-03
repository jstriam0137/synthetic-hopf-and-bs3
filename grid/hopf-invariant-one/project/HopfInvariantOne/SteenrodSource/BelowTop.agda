{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.BelowTop where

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

abstract
  Sq-additive-below-top : (n i : ℕ) (below : i < n) (p : i ≤ n)
    (x y : EM ℤ/2 n) → Sq n i p (x +ₖ y) ≡ Sq n i p x +ₖ Sq n i p y
  Sq-additive-below-top zero i below p = Empty.rec (¬-<-zero below)
  Sq-additive-below-top (suc n) i below p =
    subst (λ k → (f : EM∙ ℤ/2 (suc n) →∙ EM∙ ℤ/2 k)
      → (x y : EM ℤ/2 (suc n)) → f .fst (x +ₖ y) ≡ f .fst x +ₖ f .fst y)
      (sym (+'≡+ i (suc n) ∙ +-suc i n))
      (pointed-map-additive-below-top n i (pred-≤-pred below))
      (Sq (suc n) i p , Sq-zero (suc n) i p)

