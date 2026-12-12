{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity14 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage14 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData14 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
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
      Env14; constEnv14; restrictEnv14; makeEnv14; makePair14; lowerEnv14; makeAmbient14; localEnv14; restrictPair14; Below)
  open E public
  module P13 = Programs13.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram13)

  restrictionLine14 : {U V : Region} (j : Include U V) (x : X) (i : I) →
    Identity.Identity (constEnv14 U x) (snd (restrictPair14 {U = U} {V = V} j) x i)
  restrictionLine14 j x i = Identity.identity

  restriction14 : {U V : Region} (j : Include U V) (x : X) →
    Identity.Identity (constEnv14 U x) (restrictEnv14 {U = U} {V = V} j (constEnv14 V x))
  restriction14 j x = restrictionLine14 j x i1

  localLine14 : (p : C) (x : X) (i : I) → Identity.Identity
    (snd (makePair14 (Below p) (T p)
      (P.canonicalTotal14 (Below p) (T p) (propT p) (P.insideImage p))) x i)
    (localEnv14 p (Target.const9 (T p) {X = X} x))
  localLine14 p x i = Identity.identity

  local14 : (p : C) (x : X) → Identity.Identity
    (constEnv14 (Below p) x) (localEnv14 p (Target.const9 (T p) {X = X} x))
  local14 p x = localLine14 p x i0

  module Cell14 (U : Region) (x : X) (p : C) (u : P.Certificate U p) where
    module Cast = Operations.PathCast {A = Env14 (Below p)}
      (constEnv14 (Below p) x) (constEnv14 (Below p) x)
      (restrictEnv14 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (constEnv14 U x))
      (localEnv14 p (Target.const9 (T p) {X = X} x))
      (restriction14 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u) x)
      (local14 p x)
    constantCell14 = Cast.cast refl
  open Cell14 public using (constantCell14)

  normalizationLine14 : (U : Region) (V : Ambient) (x : X) →
    (λ (pair : P.TotalProgram14 U V) → constEnv14 U x)
    ≡ (λ pair → makeEnv14 U V pair (Target.const9 V {X = X} x))
  normalizationLine14 U V x i pair = snd (makePair14 U V pair) x i

  normalizationIdentityLine14 : (U : Region) (V : Ambient) (x : X) (i : I) →
    Identity.Identity (normalizationLine14 U V x i)
      (λ (pair : P.TotalProgram14 U V) →
        makeEnv14 U V pair (Target.const9 V {X = X} x))
  normalizationIdentityLine14 U V x i = Identity.identity

  normalizationIdentity14 : (U : Region) (V : Ambient) (x : X) →
    Identity.Identity (λ (pair : P.TotalProgram14 U V) → constEnv14 U x)
      (λ pair → makeEnv14 U V pair (Target.const9 V {X = X} x))
  normalizationIdentity14 U V x = normalizationIdentityLine14 U V x i0
