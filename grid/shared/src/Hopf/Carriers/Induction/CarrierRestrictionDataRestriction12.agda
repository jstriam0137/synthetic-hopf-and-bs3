{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataRestriction12 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData12 as PreviousPrograms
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program12; TotalProgram12; programProp12; totalProp12; canonicalProgram12; canonicalTotal12; restrictProgram12; restrictTotal12; mapProgram12; mapTotal12)
  open P public

  restrictionComposition12 : {U V W : Region} {Z : Ambient}
    (j : Include U V) (k : Include V W) (pair : TotalProgram12 W Z) →
    Id.Identity
      (restrictTotal12 {U = U} {V = V} {W = Z} j
        (restrictTotal12 {U = V} {V = W} {W = Z} k pair))
      (restrictTotal12 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair)
  restrictionComposition12 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram12 U Z}
      {x = restrictTotal12 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair}

  mappingRestriction12 : {U V : Region} {W Z : Ambient}
    (j : Include U V) (k : Inc W Z) (pair : TotalProgram12 V W) →
    Id.Identity
      (mapTotal12 {U = U} {V = W} {W = Z} k
        (restrictTotal12 {U = U} {V = V} {W = W} j pair))
      (restrictTotal12 {U = U} {V = V} {W = Z} j
        (mapTotal12 {U = V} {V = W} {W = Z} k pair))
  mappingRestriction12 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram12 U Z}
      {x = restrictTotal12 {U = U} {V = V} {W = Z} j
        (mapTotal12 {U = V} {V = W} {W = Z} k pair)}

