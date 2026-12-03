{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.TopAdditivity where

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

abstract
  Sq-additive-top : (n : ℕ) (p : n ≤ n) (x y : EM ℤ/2 n)
    → Sq n n p (x +ₖ y) ≡ Sq n n p x +ₖ Sq n n p y
  Sq-additive-top n p x y = Sq-top n p (x +ₖ y)
    ∙ cup-square-additive n x y
    ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = n +' n}) (Sq-top n p x) (Sq-top n p y))

