{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataIdentities9 where

-- Programs are combinatorial data, independent of the value type and of
-- any reader.  Their hProp proofs concern ordinary image/program spaces,
-- never the generally noncontractible ambient cochain space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)

import Hopf.Carriers.Induction.CarrierRestrictionData9 as PreviousPrograms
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

  module P = PreviousPrograms.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; Program9; TotalProgram9; programProp9; totalProp9; canonicalProgram9; canonicalTotal9; restrictProgram9; restrictTotal9; mapProgram9; mapTotal9)
  open P public

  restrictionComposition9 : {U V W : Region} {Z : Ambient}
    (j : Include U V) (k : Include V W) (pair : TotalProgram9 W Z) →
    Id.Identity
      (restrictTotal9 {U = U} {V = V} {W = Z} j
        (restrictTotal9 {U = V} {V = W} {W = Z} k pair))
      (restrictTotal9 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair)
  restrictionComposition9 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram9 U Z}
      {x = restrictTotal9 {U = U} {V = W} {W = Z} (λ p u → k p (j p u)) pair}

  mappingComposition9 : {U : Region} {V W Z : Ambient}
    (k : Inc V W) (l : Inc W Z) (pair : TotalProgram9 U V) →
    Id.Identity
      (mapTotal9 {U = U} {V = W} {W = Z} l
        (mapTotal9 {U = U} {V = V} {W = W} k pair))
      (mapTotal9 {U = U} {V = V} {W = Z} (λ d v → l d (k d v)) pair)
  mappingComposition9 {U = U} {V = V} {W = W} {Z = Z} k l pair =
    Id.identity {A = TotalProgram9 U Z}
      {x = mapTotal9 {U = U} {V = V} {W = Z} (λ d v → l d (k d v)) pair}

  mappingRestriction9 : {U V : Region} {W Z : Ambient}
    (j : Include U V) (k : Inc W Z) (pair : TotalProgram9 V W) →
    Id.Identity
      (mapTotal9 {U = U} {V = W} {W = Z} k
        (restrictTotal9 {U = U} {V = V} {W = W} j pair))
      (restrictTotal9 {U = U} {V = V} {W = Z} j
        (mapTotal9 {U = V} {V = W} {W = Z} k pair))
  mappingRestriction9 {U = U} {V = V} {W = W} {Z = Z} j k pair =
    Id.identity {A = TotalProgram9 U Z}
      {x = restrictTotal9 {U = U} {V = V} {W = Z} j
        (mapTotal9 {U = V} {V = W} {W = Z} k pair)}

