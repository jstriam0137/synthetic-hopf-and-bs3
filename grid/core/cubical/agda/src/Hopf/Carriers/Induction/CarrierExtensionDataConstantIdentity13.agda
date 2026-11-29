{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity13 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage13 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData13 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
import Hopf.Carriers.Induction.CarrierRestrictionData12 as Programs12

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
      Env12; constEnv12; makePair12; canonicalPair12;
      Env13; constEnv13; restrictEnv13; makeEnv13; makePair13; lowerEnv13; makeAmbient13; localEnv13; restrictPair13; Below)
  open E public
  module P12 = Programs12.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram12)

  restrictionLine13 : {U V : Region} (j : Include U V) (x : X) (i : I) →
    Identity.Identity (constEnv13 U x) (snd (restrictPair13 {U = U} {V = V} j) x i)
  restrictionLine13 j x i = Identity.identity

  restriction13 : {U V : Region} (j : Include U V) (x : X) →
    Identity.Identity (constEnv13 U x) (restrictEnv13 {U = U} {V = V} j (constEnv13 V x))
  restriction13 j x = restrictionLine13 j x i1

  localLine13 : (p : C) (x : X) (i : I) → Identity.Identity
    (snd (makePair13 (Below p) (T p)
      (P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p))) x i)
    (localEnv13 p (Target.const9 (T p) {X = X} x))
  localLine13 p x i = Identity.identity

  local13 : (p : C) (x : X) → Identity.Identity
    (constEnv13 (Below p) x) (localEnv13 p (Target.const9 (T p) {X = X} x))
  local13 p x = localLine13 p x i0

  module Cell13 (U : Region) (x : X) (p : C) (u : P.Certificate U p) where
    module Cast = Operations.PathCast {A = Env13 (Below p)}
      (constEnv13 (Below p) x) (constEnv13 (Below p) x)
      (restrictEnv13 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (constEnv13 U x))
      (localEnv13 p (Target.const9 (T p) {X = X} x))
      (restriction13 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u) x)
      (local13 p x)
    constantCell13 = Cast.cast refl
  open Cell13 public using (constantCell13)

  normalizationLine13 : (U : Region) (V : Ambient) (x : X) →
    (λ (pair : P.TotalProgram13 U V) → constEnv13 U x)
    ≡ (λ pair → makeEnv13 U V pair (Target.const9 V {X = X} x))
  normalizationLine13 U V x i pair = snd (makePair13 U V pair) x i

  normalizationIdentityLine13 : (U : Region) (V : Ambient) (x : X) (i : I) →
    Identity.Identity (normalizationLine13 U V x i)
      (λ (pair : P.TotalProgram13 U V) →
        makeEnv13 U V pair (Target.const9 V {X = X} x))
  normalizationIdentityLine13 U V x i = Identity.identity

  normalizationIdentity13 : (U : Region) (V : Ambient) (x : X) →
    Identity.Identity (λ (pair : P.TotalProgram13 U V) → constEnv13 U x)
      (λ pair → makeEnv13 U V pair (Target.const9 V {X = X} x))
  normalizationIdentity13 U V x = normalizationIdentityLine13 U V x i0
