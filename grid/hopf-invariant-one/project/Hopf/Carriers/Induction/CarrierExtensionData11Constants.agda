{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData11Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData11 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell10 as Cells
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity10 as Constants

import Hopf.Carriers.Induction.CarrierExtensionData10 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env10; at10; restrictEnv10; makeEnv10; localEnv10; constEnv10; makePair10; makeAmbient10; makeSource10; canonicalPair10)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram11; canonicalTotal11; mapTotal11; restrictTotal11; totalProp11; lowerProgram11; cellProgram11; totalProp10; canonicalTotal10)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (normalizedCell10)
  module TypedConstants = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (constantCell10)

  module Cell11 (U : Region) (V : Ambient) (pair : P.TotalProgram11 U V)
    (p : C) (r : rank p ≡ 10) (u : Certificate U p) where
    comparison = TypedCells.normalizedCell10 U V
      (fst pair , P.lowerProgram11 {U = U} {V = V} {image = fst pair} (snd pair))
      p u (P.cellProgram11 {U = U} {V = V} {image = fst pair} (snd pair) p r u)

  EnvironmentLayer11 : (U : Region) → Env10 U → Type ℓ
  EnvironmentLayer11 U lower = (p : C) → rank p ≡ 10 → (u : Certificate U p) →
    restrictEnv10 (P.includeFaces u) lower
    ≡ localEnv10 p (at10 lower p (u p (ident p)))

  Env11 : Region → Type ℓ
  Env11 U = Σ (Env10 U) (EnvironmentLayer11 U)
  env11 : {U : Region} (lower : Env10 U) → EnvironmentLayer11 U lower → Env11 U
  env11 lower cells = lower , cells
  lowerEnv11 : {U : Region} → Env11 U → Env10 U
  lowerEnv11 = fst
  pathEnv11 : {U : Region} (environment : Env11 U) →
    EnvironmentLayer11 U (lowerEnv11 environment)
  pathEnv11 = snd

  at11 : {U : Region} → Env11 U → (p : C) → U p → Sec (T p)
  at11 {U = U} e = at10 {U = U} (lowerEnv11 {U = U} e)

  restrictEnv11 : {U V : Region} → Include U V → Env11 V → Env11 U
  restrictEnv11 {U = U} {V = V} j e = env11 {U = U}
    (restrictEnv10 {U = U} {V = V} j (lowerEnv11 {U = V} e))
    (λ p r u → pathEnv11 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv11 : (U : Region) (V : Ambient) → P.TotalProgram11 U V → Sec V → Env11 U
  makeEnv11 U V pair s = env11 {U = U}
    (makeEnv10 U V (fst pair , P.lowerProgram11 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u i → fst (Cell11.comparison U V pair p r u i) s)

  localEnv11 : (p : C) → Sec (T p) → Env11 (Below p)
  localEnv11 p s = makeEnv11 (Below p) (T p)
    (P.canonicalTotal11 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv11 : (U : Region) → X → Env11 U
  constEnv11 U x = env11 {U = U} (constEnv10 U x)
    (λ p r u → TypedConstants.constantCell10 U x p u)

  makePair11 : (U : Region) (V : Ambient) → P.TotalProgram11 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv11 U)
  makePair11 U V pair = makeEnv11 U V pair ,
    (λ x i → env11 {U = U}
      (snd (makePair10 U V
        (fst pair , P.lowerProgram11 {U = U} {V = V} {image = fst pair} (snd pair))) x i)
      (λ p r u k → snd (Cell11.comparison U V pair p r u k) x i))

