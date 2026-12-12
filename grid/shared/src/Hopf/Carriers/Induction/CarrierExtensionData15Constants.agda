{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData15Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData15 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell14 as Cells
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity14 as Constants
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity14 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity14 as AmbientIdentities
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityPathMap as Operations

import Hopf.Carriers.Induction.CarrierExtensionData14 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env14; at14; restrictEnv14; makeEnv14; localEnv14; constEnv14; makePair14; makeAmbient14; makeSource14; canonicalPair14)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram15; canonicalTotal15; mapTotal15; restrictTotal15; totalProp15; lowerProgram15; cellProgram15; totalProp14; canonicalTotal14; TotalProgram14; restrictTotal14; mapTotal14)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (normalizedCell14)
  module TypedConstants = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (constantCell14; normalizationIdentity14)

  module Cell15 (U : Region) (V : Ambient) (pair : P.TotalProgram15 U V)
    (p : C) (r : rank p ≡ 14) (u : Certificate U p) where
    comparison = TypedCells.normalizedCell14 U V
      (fst pair , P.lowerProgram15 {U = U} {V = V} {image = fst pair} (snd pair))
      p u (P.cellProgram15 {U = U} {V = V} {image = fst pair} (snd pair) p r u)

  EnvironmentLayer15 : (U : Region) → Env14 U → Type ℓ
  EnvironmentLayer15 U lower = (p : C) → rank p ≡ 14 → (u : Certificate U p) →
    restrictEnv14 (P.includeFaces u) lower
    ≡ localEnv14 p (at14 lower p (u p (ident p)))

  Env15 : Region → Type ℓ
  Env15 U = Σ (Env14 U) (EnvironmentLayer15 U)
  env15 : {U : Region} (lower : Env14 U) → EnvironmentLayer15 U lower → Env15 U
  env15 lower cells = lower , cells
  lowerEnv15 : {U : Region} → Env15 U → Env14 U
  lowerEnv15 = fst
  pathEnv15 : {U : Region} (environment : Env15 U) →
    EnvironmentLayer15 U (lowerEnv15 environment)
  pathEnv15 = snd

  at15 : {U : Region} → Env15 U → (p : C) → U p → Sec (T p)
  at15 {U = U} e = at14 {U = U} (lowerEnv15 {U = U} e)

  restrictEnv15 : {U V : Region} → Include U V → Env15 V → Env15 U
  restrictEnv15 {U = U} {V = V} j e = env15 {U = U}
    (restrictEnv14 {U = U} {V = V} j (lowerEnv15 {U = V} e))
    (λ p r u → pathEnv15 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv15 : (U : Region) (V : Ambient) → P.TotalProgram15 U V → Sec V → Env15 U
  makeEnv15 U V pair s = env15 {U = U}
    (makeEnv14 U V (fst pair , P.lowerProgram15 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u i → fst (Cell15.comparison U V pair p r u i) s)

  localEnv15 : (p : C) → Sec (T p) → Env15 (Below p)
  localEnv15 p s = makeEnv15 (Below p) (T p)
    (P.canonicalTotal15 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv15 : (U : Region) → X → Env15 U
  constEnv15 U x = env15 {U = U} (constEnv14 U x)
    (λ p r u → TypedConstants.constantCell14 U x p u)

  module SI = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity14)
  module AI = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity14)

  module Normalization15 (U : Region) (V : Ambient) (pair : P.TotalProgram15 U V)
    (x : X) where
    lowerPair : P.TotalProgram14 U V
    lowerPair = fst pair , P.lowerProgram15 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P.TotalProgram14 R V → Env14 R
    action i R program = Right.rightPath
      (Id.apply (λ f → f program) (TypedConstants.normalizationIdentity14 R V x)) i

    source : (p : C) (u : Certificate U p) → P.TotalProgram14 (Below p) V
    source p u = P.restrictTotal14 {U = Below p} {V = U} {W = V}
      (P.includeFaces {U = U} {p = p} u) lowerPair
    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u
    localPair : (p : C) → P.TotalProgram14 (Below p) (T p)
    localPair p = P.canonicalTotal14 (Below p) (T p) (propT p) (P.insideImage p)
    target : (p : C) (u : Certificate U p) → P.TotalProgram14 (Below p) V
    target p u = P.mapTotal14 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (restrictEnv14 {U = Below p} {V = U}
          (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
    sourceIdentity i p u = Id.reverse (Id.apply
      (λ f → f (Target.const9 V {X = X} x))
      (SI.sourceIdentity14 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V lowerPair))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (localEnv14 p (Target.res9 {U = T p} {V = V}
          (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
    targetIdentity i p u = Id.reverse (Id.apply
      (λ normalized → fst normalized (Target.const9 V {X = X} x))
      (AI.ambientIdentity14 (Below p) {V = T p} {W = V}
        (inclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P.TotalProgram14 (Below p) V} {B = Env14 (Below p)}
      (action i (Below p)) (source p u) (target p u)
      (restrictEnv14 {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) (action i U lowerPair))
      (localEnv14 p (Target.res9 {U = T p} {V = V}
        (inclusion p u) {X = X} (Target.const9 V {X = X} x)))
      (sourceIdentity i p u) (targetIdentity i p u)

    path : constEnv15 U x ≡ makeEnv15 U V pair (Target.const9 V {X = X} x)
    path i = env15 {U = U} (action i U lowerPair)
      (λ p r u → Cell.mapPath i p u
        (P.cellProgram15 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  makePair15 : (U : Region) (V : Ambient) → P.TotalProgram15 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv15 U)
  makePair15 U V pair = makeEnv15 U V pair , Normalization15.path U V pair
