{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity14 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage14 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient14 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Carriers.Induction.CarrierRestrictionData13 as Programs13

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
      Env13; constEnv13; makePair13; canonicalPair13;
      Env14; constEnv14; restrictEnv14; makeEnv14; makePair14; lowerEnv14; makeAmbient14)
  open E public
  module P13 = Programs13.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram13)

  ambientIdentityLine14 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram14 U V) (i : I) → Identity.Identity
      (makeAmbient14 U {V = V} {W = W} j pair i)
      (makePair14 U W (P.mapTotal14 {U = U} {V = V} {W = W} j pair))
  ambientIdentityLine14 U {V = V} {W = W} j pair i = Identity.identity

  ambientIdentity14 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram14 U V) → Identity.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv14 U) (makePair14 U V pair))
      (makePair14 U W (P.mapTotal14 {U = U} {V = V} {W = W} j pair))
  ambientIdentity14 U {V = V} {W = W} j pair =
    ambientIdentityLine14 U {V = V} {W = W} j pair i0
