{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module QuaternionicHopfInvariant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int using (abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout using (inl)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; congSuspIso)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import Cubical.ZCohomology.Properties using (coHomGr≅coHomRedGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (isGenerator≃ℤ)
open import Hopf.Spheres.Index using (quaternionic⁺)
import HopfStable.PositiveHopf as Positive
import HopfPrimitiveSquare as Primitive
import QuaternionicEuler as Euler
import QuaternionicThomSquare as Thom

-- A single north-pole chart suffices to orient the sphere bundle over S⁴.
module SphereBundle (f : S₊∙ 7 →∙ S₊∙ 4) (D : S₊ 4 → Type₀)
  (q : Iso (D north) (S₊ 3)) (total : Σ (S₊ 4) D ≃ S₊ 7)
  (projects : (x : S₊ 7) → fst f x ≡ fst (invEq total x)) where
  private
    module Eu = Euler.Bundle D q total
    module S = Thom.Square (S₊∙ 4) D Euler.sphere-paths (congSuspIso q) refl
    module C = Primitive.Cofiber f

    top : GroupEquiv (coHomGr 4 (S₊ 4)) (coHomGr 8 S.T.Ẽ)
    top = compGroupEquiv (Eu.Seq.ϕ 4) (coHomGr≅coHomRedGr 7 (S.T.Ẽ , inl tt))

    square-generates : isGenerator≃ℤ (coHomGr 8 S.T.Ẽ) (S.U ⌣ S.U)
    square-generates = subst (isGenerator≃ℤ (coHomGr 8 S.T.Ẽ)) (sym S.square-is-thom-euler)
      (Primitive.primitive-image top Eu.Seq.e Eu.euler-generates)

  invariant-unit : abs (HopfInvariant 2 f) ≡ 1
  invariant-unit = C.primitive-square-along (C.from-total D total projects) S.U square-generates

-- Specialization to the same construction used by the grid Hopf class.
module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
  (l : isEquiv (raw e)) (r : isEquiv (λ x → raw x e)) where
  module P = Positive.Construction quaternionic⁺ e raw l r
  module U = P.Uniform
  private
    module B = SphereBundle P.projection-pointed U.family (equivToIso U.northChart)
      U.totalEquiv (λ _ → refl)

  projection-invariant-unit : abs (HopfInvariant 2 P.projection-pointed) ≡ 1
  projection-invariant-unit = B.invariant-unit
