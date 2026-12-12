{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity12 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage12 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient12 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Carriers.Induction.CarrierRestrictionData11 as Programs11

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (X : Type ℓ)
  where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
    using (Region; Ambient; Image; Include; Inc; Sec; module Target; module P;
      Env11; constEnv11; makePair11; canonicalPair11;
      Env12; constEnv12; restrictEnv12; makeEnv12; makePair12; lowerEnv12; makeAmbient12)
  open E public
  module P11 = Programs11.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram11)

  ambientIdentityLine12 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram12 U V) (i : I) → Identity.Identity
      (makeAmbient12 U {V = V} {W = W} j pair i)
      (makePair12 U W (P.mapTotal12 {U = U} {V = V} {W = W} j pair))
  ambientIdentityLine12 U {V = V} {W = W} j pair i = Identity.identity

  ambientIdentity12 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram12 U V) → Identity.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv12 U) (makePair12 U V pair))
      (makePair12 U W (P.mapTotal12 {U = U} {V = V} {W = W} j pair))
  ambientIdentity12 U {V = V} {W = W} j pair =
    ambientIdentityLine12 U {V = V} {W = W} j pair i0
