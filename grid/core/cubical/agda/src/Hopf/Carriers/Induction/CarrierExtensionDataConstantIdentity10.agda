{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity10 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage10 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData10 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
import Hopf.Carriers.Induction.CarrierRestrictionData9 as Programs9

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
      Env9; constEnv9; makePair9; canonicalPair9;
      Env10; constEnv10; restrictEnv10; makeEnv10; makePair10; lowerEnv10; makeAmbient10; localEnv10; restrictPair10; Below)
  open E public
  module P9 = Programs9.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram9)

  restrictionLine10 : {U V : Region} (j : Include U V) (x : X) (i : I) →
    Identity.Identity (constEnv10 U x) (snd (restrictPair10 {U = U} {V = V} j) x i)
  restrictionLine10 j x i = Identity.identity

  restriction10 : {U V : Region} (j : Include U V) (x : X) →
    Identity.Identity (constEnv10 U x) (restrictEnv10 {U = U} {V = V} j (constEnv10 V x))
  restriction10 j x = restrictionLine10 j x i1

  localLine10 : (p : C) (x : X) (i : I) → Identity.Identity
    (constEnv10 (Below p) x)
    (snd (makePair10 (Below p) (T p)
      (P.canonicalTotal10 (Below p) (T p) (propT p) (P.insideImage p))) x i)
  localLine10 p x i = Identity.identity

  local10 : (p : C) (x : X) → Identity.Identity
    (constEnv10 (Below p) x) (localEnv10 p (Target.const9 (T p) {X = X} x))
  local10 p x = localLine10 p x i1

  module Cell10 (U : Region) (x : X) (p : C) (u : P.Certificate U p) where
    module Cast = Operations.PathCast {A = Env10 (Below p)}
      (constEnv10 (Below p) x) (constEnv10 (Below p) x)
      (restrictEnv10 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (constEnv10 U x))
      (localEnv10 p (Target.const9 (T p) {X = X} x))
      (restriction10 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u) x)
      (local10 p x)
    constantCell10 = Cast.cast refl
  open Cell10 public using (constantCell10)

  normalizationLine10 : (U : Region) (V : Ambient) (x : X) →
    (λ (pair : P.TotalProgram10 U V) → constEnv10 U x)
    ≡ (λ pair → makeEnv10 U V pair (Target.const9 V {X = X} x))
  normalizationLine10 U V x i pair = snd (makePair10 U V pair) x i

  normalizationIdentityLine10 : (U : Region) (V : Ambient) (x : X) (i : I) →
    Identity.Identity (λ (pair : P.TotalProgram10 U V) → constEnv10 U x)
      (normalizationLine10 U V x i)
  normalizationIdentityLine10 U V x i = Identity.identity

  normalizationIdentity10 : (U : Region) (V : Ambient) (x : X) →
    Identity.Identity (λ (pair : P.TotalProgram10 U V) → constEnv10 U x)
      (λ pair → makeEnv10 U V pair (Target.const9 V {X = X} x))
  normalizationIdentity10 U V x = normalizationIdentityLine10 U V x i1
