{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData13Constants where

-- An environment contains actual carrier sections and actual paths among
-- their restrictions. It is not asserted to be a proposition.  Only the
-- combinatorial programs used to construct it have the hProp property.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData13 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell12 as Cells
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity12 as Constants
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity12 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity12 as AmbientIdentities
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityPathMap as Operations

import Hopf.Carriers.Induction.CarrierExtensionData12 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env12; at12; restrictEnv12; makeEnv12; localEnv12; constEnv12; makePair12; makeAmbient12; makeSource12; canonicalPair12)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram13; canonicalTotal13; mapTotal13; restrictTotal13; totalProp13; lowerProgram13; cellProgram13; totalProp12; canonicalTotal12; TotalProgram12; restrictTotal12; mapTotal12)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (normalizedCell12)
  module TypedConstants = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (constantCell12; normalizationIdentity12)

  module Cell13 (U : Region) (V : Ambient) (pair : P.TotalProgram13 U V)
    (p : C) (r : rank p ≡ 12) (u : Certificate U p) where
    comparison = TypedCells.normalizedCell12 U V
      (fst pair , P.lowerProgram13 {U = U} {V = V} {image = fst pair} (snd pair))
      p u (P.cellProgram13 {U = U} {V = V} {image = fst pair} (snd pair) p r u)

  EnvironmentLayer13 : (U : Region) → Env12 U → Type ℓ
  EnvironmentLayer13 U lower = (p : C) → rank p ≡ 12 → (u : Certificate U p) →
    restrictEnv12 (P.includeFaces u) lower
    ≡ localEnv12 p (at12 lower p (u p (ident p)))

  Env13 : Region → Type ℓ
  Env13 U = Σ (Env12 U) (EnvironmentLayer13 U)
  env13 : {U : Region} (lower : Env12 U) → EnvironmentLayer13 U lower → Env13 U
  env13 lower cells = lower , cells
  lowerEnv13 : {U : Region} → Env13 U → Env12 U
  lowerEnv13 = fst
  pathEnv13 : {U : Region} (environment : Env13 U) →
    EnvironmentLayer13 U (lowerEnv13 environment)
  pathEnv13 = snd

  at13 : {U : Region} → Env13 U → (p : C) → U p → Sec (T p)
  at13 {U = U} e = at12 {U = U} (lowerEnv13 {U = U} e)

  restrictEnv13 : {U V : Region} → Include U V → Env13 V → Env13 U
  restrictEnv13 {U = U} {V = V} j e = env13 {U = U}
    (restrictEnv12 {U = U} {V = V} j (lowerEnv13 {U = V} e))
    (λ p r u → pathEnv13 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv13 : (U : Region) (V : Ambient) → P.TotalProgram13 U V → Sec V → Env13 U
  makeEnv13 U V pair s = env13 {U = U}
    (makeEnv12 U V (fst pair , P.lowerProgram13 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u i → fst (Cell13.comparison U V pair p r u i) s)

  localEnv13 : (p : C) → Sec (T p) → Env13 (Below p)
  localEnv13 p s = makeEnv13 (Below p) (T p)
    (P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv13 : (U : Region) → X → Env13 U
  constEnv13 U x = env13 {U = U} (constEnv12 U x)
    (λ p r u → TypedConstants.constantCell12 U x p u)

  module SI = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity12)
  module AI = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity12)

  module Normalization13 (U : Region) (V : Ambient) (pair : P.TotalProgram13 U V)
    (x : X) where
    lowerPair : P.TotalProgram12 U V
    lowerPair = fst pair , P.lowerProgram13 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P.TotalProgram12 R V → Env12 R
    action i R program = Right.rightPath
      (Id.apply (λ f → f program) (TypedConstants.normalizationIdentity12 R V x)) i

    source : (p : C) (u : Certificate U p) → P.TotalProgram12 (Below p) V
    source p u = P.restrictTotal12 {U = Below p} {V = U} {W = V}
      (P.includeFaces {U = U} {p = p} u) lowerPair
    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u
    localPair : (p : C) → P.TotalProgram12 (Below p) (T p)
    localPair p = P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p)
    target : (p : C) (u : Certificate U p) → P.TotalProgram12 (Below p) V
    target p u = P.mapTotal12 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (restrictEnv12 {U = Below p} {V = U}
          (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
    sourceIdentity i p u = Id.reverse (Id.apply
      (λ f → f (Target.const9 V {X = X} x))
      (SI.sourceIdentity12 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V lowerPair))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (localEnv12 p (Target.res9 {U = T p} {V = V}
          (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
    targetIdentity i p u = Id.reverse (Id.apply
      (λ normalized → fst normalized (Target.const9 V {X = X} x))
      (AI.ambientIdentity12 (Below p) {V = T p} {W = V}
        (inclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P.TotalProgram12 (Below p) V} {B = Env12 (Below p)}
      (action i (Below p)) (source p u) (target p u)
      (restrictEnv12 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
      (localEnv12 p (Target.res9 {U = T p} {V = V}
        (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
      (sourceIdentity i p u) (targetIdentity i p u)

    path : constEnv13 U x ≡ makeEnv13 U V pair (Target.const9 V {X = X} x)
    path i = env13 {U = U} (action i U lowerPair)
      (λ p r u → Cell.mapPath i p u
        (P.cellProgram13 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  makePair13 : (U : Region) (V : Ambient) → P.TotalProgram13 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)
  makePair13 U V pair = makeEnv13 U V pair , Normalization13.path U V pair
