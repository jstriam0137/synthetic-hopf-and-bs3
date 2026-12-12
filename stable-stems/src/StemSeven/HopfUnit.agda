{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from QuaternionicHopfInvariant in the third-stem proof.
module StemSeven.HopfUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int using (abs; pos; -_; abs→⊎)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Sum.Base using (_⊎_)
import Cubical.HITs.PropositionalTruncation as PT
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
import StemSeven.PrimitiveSquare as Primitive
import StemSeven.Euler as Euler
import StemSeven.ThomSquare as Thom
open import StemSeven.FibreTotal using (module Fibres)

-- A single north-pole chart suffices to orient the sphere bundle over S⁸.
module SphereBundle (f : S₊∙ 15 →∙ S₊∙ 8) (D : S₊ 8 → Type₀)
  (q : Iso (D north) (S₊ 7)) (total : Σ (S₊ 8) D ≃ S₊ 15)
  (projects : (x : S₊ 15) → fst f x ≡ fst (invEq total x)) where
  private
    module Eu = Euler.Bundle D q total
    module S = Thom.Square (S₊∙ 8) D Euler.sphere-paths (congSuspIso q) refl
    module C = Primitive.Cofiber f

    top : GroupEquiv (coHomGr 8 (S₊ 8)) (coHomGr 16 S.T.Ẽ)
    top = compGroupEquiv (Eu.Seq.ϕ 8) (coHomGr≅coHomRedGr 15 (S.T.Ẽ , inl tt))

    square-generates : isGenerator≃ℤ (coHomGr 16 S.T.Ẽ) (S.U ⌣ S.U)
    square-generates = subst (isGenerator≃ℤ (coHomGr 16 S.T.Ẽ)) (sym S.square-is-thom-euler)
      (Primitive.primitive-image top Eu.Seq.e Eu.euler-generates)

  invariant-unit : abs (HopfInvariant 6 f) ≡ 1
  invariant-unit = C.primitive-square-along (C.from-total D total projects) S.U square-generates

private
  module At (f : S₊∙ 15 →∙ S₊∙ 8) (q : fiber (fst f) north ≃ S₊ 7) where
    open Fibres f
    module B = SphereBundle f D (equivToIso q) total (λ _ → refl)

    unit : abs (HopfInvariant 6 f) ≡ 1
    unit = B.invariant-unit

-- No chart is chosen outside the propositional elimination.
abstract
  invariant-unit : (f : S₊∙ 15 →∙ S₊∙ 8)
    → PT.∥ fiber (fst f) north ≃ S₊ 7 ∥₁ → abs (HopfInvariant 6 f) ≡ 1
  invariant-unit f = PT.rec (isSetℕ _ _) (At.unit f)

  invariant-signed : (f : S₊∙ 15 →∙ S₊∙ 8)
    → PT.∥ fiber (fst f) north ≃ S₊ 7 ∥₁
    → (HopfInvariant 6 f ≡ pos 1) ⊎ (HopfInvariant 6 f ≡ - pos 1)
  invariant-signed f q = abs→⊎ _ 1 (invariant-unit f q)
