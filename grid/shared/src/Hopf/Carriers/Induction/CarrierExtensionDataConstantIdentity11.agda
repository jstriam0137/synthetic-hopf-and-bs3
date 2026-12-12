{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity11 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage11 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData11 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
import Hopf.Carriers.Induction.CarrierRestrictionData10 as Programs10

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
      Env10; constEnv10; makePair10; canonicalPair10;
      Env11; constEnv11; restrictEnv11; makeEnv11; makePair11; lowerEnv11; makeAmbient11; localEnv11; restrictPair11; Below)
  open E public
  module P10 = Programs10.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram10)

  restrictionLine11 : {U V : Region} (j : Include U V) (x : X) (i : I) →
    Identity.Identity (constEnv11 U x) (snd (restrictPair11 {U = U} {V = V} j) x i)
  restrictionLine11 j x i = Identity.identity

  restriction11 : {U V : Region} (j : Include U V) (x : X) →
    Identity.Identity (constEnv11 U x) (restrictEnv11 {U = U} {V = V} j (constEnv11 V x))
  restriction11 j x = restrictionLine11 j x i1

  localLine11 : (p : C) (x : X) (i : I) → Identity.Identity
    (constEnv11 (Below p) x)
    (snd (makePair11 (Below p) (T p)
      (P.canonicalTotal11 (Below p) (T p) (propT p) (P.insideImage p))) x i)
  localLine11 p x i = Identity.identity

  local11 : (p : C) (x : X) → Identity.Identity
    (constEnv11 (Below p) x) (localEnv11 p (Target.const9 (T p) {X = X} x))
  local11 p x = localLine11 p x i1

  module Cell11 (U : Region) (x : X) (p : C) (u : P.Certificate U p) where
    module Cast = Operations.PathCast {A = Env11 (Below p)}
      (constEnv11 (Below p) x) (constEnv11 (Below p) x)
      (restrictEnv11 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (constEnv11 U x))
      (localEnv11 p (Target.const9 (T p) {X = X} x))
      (restriction11 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u) x)
      (local11 p x)
    constantCell11 = Cast.cast refl
  open Cell11 public using (constantCell11)

  normalizationLine11 : (U : Region) (V : Ambient) (x : X) →
    (λ (pair : P.TotalProgram11 U V) → constEnv11 U x)
    ≡ (λ pair → makeEnv11 U V pair (Target.const9 V {X = X} x))
  normalizationLine11 U V x i pair = snd (makePair11 U V pair) x i

  normalizationIdentityLine11 : (U : Region) (V : Ambient) (x : X) (i : I) →
    Identity.Identity (λ (pair : P.TotalProgram11 U V) → constEnv11 U x)
      (normalizationLine11 U V x i)
  normalizationIdentityLine11 U V x i = Identity.identity

  normalizationIdentity11 : (U : Region) (V : Ambient) (x : X) →
    Identity.Identity (λ (pair : P.TotalProgram11 U V) → constEnv11 U x)
      (λ pair → makeEnv11 U V pair (Target.const9 V {X = X} x))
  normalizationIdentity11 U V x = normalizationIdentityLine11 U V x i1
