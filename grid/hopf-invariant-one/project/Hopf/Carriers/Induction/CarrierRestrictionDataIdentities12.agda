{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataIdentities12 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionDataComposition12 as Composition
import Hopf.Carriers.Induction.CarrierRestrictionDataRestriction12 as Restriction
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityPathMap as Operations

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  where

  module Composed = Composition.Construction C D pr le weak rank ident T propT inside
    using (module P; mappingComposition12)
  open Composed public
  module Restricted = Restriction.Construction C D pr le weak rank ident T propT inside
    using (restrictionComposition12; mappingRestriction12)
  open Restricted public
