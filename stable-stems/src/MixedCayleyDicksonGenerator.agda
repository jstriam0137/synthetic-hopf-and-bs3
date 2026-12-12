{-# OPTIONS --safe --cubical --guardedness #-}
module MixedCayleyDicksonGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import CayleyDicksonPointedProjection using (suspended-hopf-class)
open import CayleyDicksonOrder as Order public using (period; twelve-nonzero)
import MixedEightNonzero as Mixed

-- The suspension of the specified pointed projection itself generates π₈(S⁵).
eight-nonzero : ¬ (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]· suspended-hopf-class ≡ 1π' 8)
eight-nonzero = Mixed.eight-nonzero

private module Gen = Order.GivenNonzero eight-nonzero

equivalence : GroupEquiv (ℤGroup/ 24) (π'Gr 7 (S₊∙ 5))
equivalence = Gen.equivalence

at-one : fst (fst equivalence) (1 , tt) ≡ suspended-hopf-class
at-one = Gen.at-one
