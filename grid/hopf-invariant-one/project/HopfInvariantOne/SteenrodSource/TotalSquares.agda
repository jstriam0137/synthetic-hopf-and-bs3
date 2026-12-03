{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.TotalSquares where

-- The actual constructed squares, extended by zero above the unstable
-- range, act additively on the direct sum of all cohomological degrees.
-- Their zeroth operation is proved to be the identity from the actual
-- geometric normalization theorem. Conventional Adem remains an input.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Cohomology.EilenbergMacLane.Base
import HopfInvariantOne.Algebra.GradedOperations as Graded
import HopfInvariantOne.Algebra.PrimaryAdem as Primary
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.Additivity using (SqH-hom)
open import HopfInvariantOne.SteenrodSource.Normalization using (SqH-normalization)

open PlusBis

module Construction {ℓ} (A : Type ℓ) where
  groups : ℕ → AbGroup ℓ
  groups n = coHomGr n ℤ/2 A

  module Operations = Graded.BoundedTotal groups (λ n i → i +' n)
    (λ n i p → SqH-hom {A = A} n i p)
  open Operations public

  Sq-normalization : (x : total .fst) → Sq 0 .fst x ≡ x
  Sq-normalization = Operations.H.hom-agreement total (Sq 0) idGroupHom
    (λ n u → Sq-below n 0 zero-≤ u ∙ cong (ι n) (SqH-normalization {A = A} n zero-≤ u))

  -- The still-open Adem identity is stated for these particular maps.
  -- An instance must prove it; this record is not an axiom.
  RemainingLaws : Type ℓ
  RemainingLaws = Primary.AdemLaws total Sq

  laws : RemainingLaws → Primary.SquareLaws total Sq
  laws = Primary.normalized-laws total Sq Sq-normalization

  action : RemainingLaws → Primary.SquareAction total
  action p = Primary.action-from-laws total Sq (laws p)

module Naturality {ℓ ℓ′} {A : Type ℓ} {B : Type ℓ′} (f : A → B) where
  module Source = Construction B
  module Target = Construction A
  module Maps = Graded.BoundedTotalNaturality Source.groups Target.groups (λ n i → i +' n)
    (λ n i p → SqH-hom {A = B} n i p) (λ n i p → SqH-hom {A = A} n i p)
    (λ n → coHomHom {A = A} {B = B} n f) (λ n i p u → SqH-natural {A = A} {B = B} f n i p u)
  open Maps public using (pullback; Sq-natural)
