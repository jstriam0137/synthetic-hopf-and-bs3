{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData14Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData14 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell13 as Cells
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity13 as Constants
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity13 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity13 as AmbientIdentities
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityPathMap as Operations

import Hopf.Carriers.Induction.CarrierExtensionData13 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env13; at13; restrictEnv13; makeEnv13; localEnv13; constEnv13; makePair13; makeAmbient13; makeSource13; canonicalPair13)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram14; canonicalTotal14; mapTotal14; restrictTotal14; totalProp14; lowerProgram14; cellProgram14; totalProp13; canonicalTotal13; TotalProgram13; restrictTotal13; mapTotal13)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (normalizedCell13)
  module TypedConstants = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (constantCell13; normalizationIdentity13)

  module Cell14 (U : Region) (V : Ambient) (pair : P.TotalProgram14 U V)
    (p : C) (r : rank p ≡ 13) (u : Certificate U p) where
    comparison = TypedCells.normalizedCell13 U V
      (fst pair , P.lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair))
      p u (P.cellProgram14 {U = U} {V = V} {image = fst pair} (snd pair) p r u)

  EnvironmentLayer14 : (U : Region) → Env13 U → Type ℓ
  EnvironmentLayer14 U lower = (p : C) → rank p ≡ 13 → (u : Certificate U p) →
    restrictEnv13 (P.includeFaces u) lower
    ≡ localEnv13 p (at13 lower p (u p (ident p)))

  Env14 : Region → Type ℓ
  Env14 U = Σ (Env13 U) (EnvironmentLayer14 U)
  env14 : {U : Region} (lower : Env13 U) → EnvironmentLayer14 U lower → Env14 U
  env14 lower cells = lower , cells
  lowerEnv14 : {U : Region} → Env14 U → Env13 U
  lowerEnv14 = fst
  pathEnv14 : {U : Region} (environment : Env14 U) →
    EnvironmentLayer14 U (lowerEnv14 environment)
  pathEnv14 = snd

  at14 : {U : Region} → Env14 U → (p : C) → U p → Sec (T p)
  at14 {U = U} e = at13 {U = U} (lowerEnv14 {U = U} e)

  restrictEnv14 : {U V : Region} → Include U V → Env14 V → Env14 U
  restrictEnv14 {U = U} {V = V} j e = env14 {U = U}
    (restrictEnv13 {U = U} {V = V} j (lowerEnv14 {U = V} e))
    (λ p r u → pathEnv14 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv14 : (U : Region) (V : Ambient) → P.TotalProgram14 U V → Sec V → Env14 U
  makeEnv14 U V pair s = env14 {U = U}
    (makeEnv13 U V (fst pair , P.lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u i → fst (Cell14.comparison U V pair p r u i) s)

  localEnv14 : (p : C) → Sec (T p) → Env14 (Below p)
  localEnv14 p s = makeEnv14 (Below p) (T p)
    (P.canonicalTotal14 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv14 : (U : Region) → X → Env14 U
  constEnv14 U x = env14 {U = U} (constEnv13 U x)
    (λ p r u → TypedConstants.constantCell13 U x p u)

  module SI = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity13)
  module AI = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity13)

  module Normalization14 (U : Region) (V : Ambient) (pair : P.TotalProgram14 U V)
    (x : X) where
    lowerPair : P.TotalProgram13 U V
    lowerPair = fst pair , P.lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P.TotalProgram13 R V → Env13 R
    action i R program = Right.rightPath
      (Id.apply (λ f → f program) (TypedConstants.normalizationIdentity13 R V x)) i

    source : (p : C) (u : Certificate U p) → P.TotalProgram13 (Below p) V
    source p u = P.restrictTotal13 {U = Below p} {V = U} {W = V}
      (P.includeFaces {U = U} {p = p} u) lowerPair
    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u
    localPair : (p : C) → P.TotalProgram13 (Below p) (T p)
    localPair p = P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p)
    target : (p : C) (u : Certificate U p) → P.TotalProgram13 (Below p) V
    target p u = P.mapTotal13 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (restrictEnv13 {U = Below p} {V = U}
          (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
    sourceIdentity i p u = Id.reverse (Id.apply
      (λ f → f (Target.const9 V {X = X} x))
      (SI.sourceIdentity13 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V lowerPair))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (localEnv13 p (Target.res9 {U = T p} {V = V}
          (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
    targetIdentity i p u = Id.reverse (Id.apply
      (λ normalized → fst normalized (Target.const9 V {X = X} x))
      (AI.ambientIdentity13 (Below p) {V = T p} {W = V}
        (inclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P.TotalProgram13 (Below p) V} {B = Env13 (Below p)}
      (action i (Below p)) (source p u) (target p u)
      (restrictEnv13 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
      (localEnv13 p (Target.res9 {U = T p} {V = V}
        (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
      (sourceIdentity i p u) (targetIdentity i p u)

    path : constEnv14 U x ≡ makeEnv14 U V pair (Target.const9 V {X = X} x)
    path i = env14 {U = U} (action i U lowerPair)
      (λ p r u → Cell.mapPath i p u
        (P.cellProgram14 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  makePair14 : (U : Region) (V : Ambient) → P.TotalProgram14 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)
  makePair14 U V pair = makeEnv14 U V pair , Normalization14.path U V pair
