{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataRestriction14 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData14 as PreviousPrograms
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program14; TotalProgram14; programProp14; totalProp14; canonicalProgram14; canonicalTotal14; restrictProgram14; restrictTotal14; mapProgram14; mapTotal14)
  open P public

  restrictionComposition14 : {U V W : Region} {Z : Ambient}
    (j : Include U V) (k : Include V W) (pair : TotalProgram14 W Z) →
    Id.Identity
      (restrictTotal14 {U = U} {V = V} {W = Z} j
        (restrictTotal14 {U = V} {V = W} {W = Z} k pair))
      (restrictTotal14 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair)
  restrictionComposition14 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram14 U Z}
      {x = restrictTotal14 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair}

  mappingRestriction14 : {U V : Region} {W Z : Ambient}
    (j : Include U V) (k : Inc W Z) (pair : TotalProgram14 V W) →
    Id.Identity
      (mapTotal14 {U = U} {V = W} {W = Z} k
        (restrictTotal14 {U = U} {V = V} {W = W} j pair))
      (restrictTotal14 {U = U} {V = V} {W = Z} j
        (mapTotal14 {U = V} {V = W} {W = Z} k pair))
  mappingRestriction14 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram14 U Z}
      {x = restrictTotal14 {U = U} {V = V} {W = Z} j
        (mapTotal14 {U = V} {V = W} {W = Z} k pair)}

