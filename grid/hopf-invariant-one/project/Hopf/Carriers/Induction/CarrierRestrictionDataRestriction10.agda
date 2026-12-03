{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataRestriction10 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData10 as PreviousPrograms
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program10; TotalProgram10; programProp10; totalProp10; canonicalProgram10; canonicalTotal10; restrictProgram10; restrictTotal10; mapProgram10; mapTotal10)
  open P public

  restrictionComposition10 : {U V W : Region} {Z : Ambient}
    (j : Include U V) (k : Include V W) (pair : TotalProgram10 W Z) →
    Id.Identity
      (restrictTotal10 {U = U} {V = V} {W = Z} j
        (restrictTotal10 {U = V} {V = W} {W = Z} k pair))
      (restrictTotal10 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair)
  restrictionComposition10 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram10 U Z}
      {x = restrictTotal10 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair}

  mappingRestriction10 : {U V : Region} {W Z : Ambient}
    (j : Include U V) (k : Inc W Z) (pair : TotalProgram10 V W) →
    Id.Identity
      (mapTotal10 {U = U} {V = W} {W = Z} k
        (restrictTotal10 {U = U} {V = V} {W = W} j pair))
      (restrictTotal10 {U = U} {V = V} {W = Z} j
        (mapTotal10 {U = V} {V = W} {W = Z} k pair))
  mappingRestriction10 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram10 U Z}
      {x = restrictTotal10 {U = U} {V = V} {W = Z} j
        (mapTotal10 {U = V} {V = W} {W = Z} k pair)}

