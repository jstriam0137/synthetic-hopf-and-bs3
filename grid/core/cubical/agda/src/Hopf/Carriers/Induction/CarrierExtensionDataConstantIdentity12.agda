{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity12 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage12 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData12 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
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
      Env12; constEnv12; restrictEnv12; makeEnv12; makePair12; lowerEnv12; makeAmbient12; localEnv12; restrictPair12; Below)
  open E public
  module P11 = Programs11.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram11)

  restrictionLine12 : {U V : Region} (j : Include U V) (x : X) (i : I) →
    Identity.Identity (constEnv12 U x) (snd (restrictPair12 {U = U} {V = V} j) x i)
  restrictionLine12 j x i = Identity.identity

  restriction12 : {U V : Region} (j : Include U V) (x : X) →
    Identity.Identity (constEnv12 U x) (restrictEnv12 {U = U} {V = V} j (constEnv12 V x))
  restriction12 j x = restrictionLine12 j x i1

  localLine12 : (p : C) (x : X) (i : I) → Identity.Identity
    (constEnv12 (Below p) x)
    (snd (makePair12 (Below p) (T p)
      (P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p))) x i)
  localLine12 p x i = Identity.identity

  local12 : (p : C) (x : X) → Identity.Identity
    (constEnv12 (Below p) x) (localEnv12 p (Target.const9 (T p) {X = X} x))
  local12 p x = localLine12 p x i1

  module Cell12 (U : Region) (x : X) (p : C) (u : P.Certificate U p) where
    module Cast = Operations.PathCast {A = Env12 (Below p)}
      (constEnv12 (Below p) x) (constEnv12 (Below p) x)
      (restrictEnv12 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (constEnv12 U x))
      (localEnv12 p (Target.const9 (T p) {X = X} x))
      (restriction12 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u) x)
      (local12 p x)
    constantCell12 = Cast.cast refl
  open Cell12 public using (constantCell12)

  normalizationLine12 : (U : Region) (V : Ambient) (x : X) →
    (λ (pair : P.TotalProgram12 U V) → constEnv12 U x)
    ≡ (λ pair → makeEnv12 U V pair (Target.const9 V {X = X} x))
  normalizationLine12 U V x i pair = snd (makePair12 U V pair) x i

  normalizationIdentityLine12 : (U : Region) (V : Ambient) (x : X) (i : I) →
    Identity.Identity (λ (pair : P.TotalProgram12 U V) → constEnv12 U x)
      (normalizationLine12 U V x i)
  normalizationIdentityLine12 U V x i = Identity.identity

  normalizationIdentity12 : (U : Region) (V : Ambient) (x : X) →
    Identity.Identity (λ (pair : P.TotalProgram12 U V) → constEnv12 U x)
      (λ pair → makeEnv12 U V pair (Target.const9 V {X = X} x))
  normalizationIdentity12 U V x = normalizationIdentityLine12 U V x i1
