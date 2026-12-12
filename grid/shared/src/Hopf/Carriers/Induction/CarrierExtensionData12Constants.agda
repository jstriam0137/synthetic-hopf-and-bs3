{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData12Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData12 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell11 as Cells
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity11 as Constants

import Hopf.Carriers.Induction.CarrierExtensionData11 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env11; at11; restrictEnv11; makeEnv11; localEnv11; constEnv11; makePair11; makeAmbient11; makeSource11; canonicalPair11)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram12; canonicalTotal12; mapTotal12; restrictTotal12; totalProp12; lowerProgram12; cellProgram12; totalProp11; canonicalTotal11)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (normalizedCell11)
  module TypedConstants = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (constantCell11)

  module Cell12 (U : Region) (V : Ambient) (pair : P.TotalProgram12 U V)
    (p : C) (r : rank p ≡ 11) (u : Certificate U p) where
    comparison = TypedCells.normalizedCell11 U V
      (fst pair , P.lowerProgram12 {U = U} {V = V} {image = fst pair} (snd pair))
      p u (P.cellProgram12 {U = U} {V = V} {image = fst pair} (snd pair) p r u)

  EnvironmentLayer12 : (U : Region) → Env11 U → Type ℓ
  EnvironmentLayer12 U lower = (p : C) → rank p ≡ 11 → (u : Certificate U p) →
    restrictEnv11 (P.includeFaces u) lower
    ≡ localEnv11 p (at11 lower p (u p (ident p)))

  Env12 : Region → Type ℓ
  Env12 U = Σ (Env11 U) (EnvironmentLayer12 U)
  env12 : {U : Region} (lower : Env11 U) → EnvironmentLayer12 U lower → Env12 U
  env12 lower cells = lower , cells
  lowerEnv12 : {U : Region} → Env12 U → Env11 U
  lowerEnv12 = fst
  pathEnv12 : {U : Region} (environment : Env12 U) →
    EnvironmentLayer12 U (lowerEnv12 environment)
  pathEnv12 = snd

  at12 : {U : Region} → Env12 U → (p : C) → U p → Sec (T p)
  at12 {U = U} e = at11 {U = U} (lowerEnv12 {U = U} e)

  restrictEnv12 : {U V : Region} → Include U V → Env12 V → Env12 U
  restrictEnv12 {U = U} {V = V} j e = env12 {U = U}
    (restrictEnv11 {U = U} {V = V} j (lowerEnv12 {U = V} e))
    (λ p r u → pathEnv12 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv12 : (U : Region) (V : Ambient) → P.TotalProgram12 U V → Sec V → Env12 U
  makeEnv12 U V pair s = env12 {U = U}
    (makeEnv11 U V (fst pair , P.lowerProgram12 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u i → fst (Cell12.comparison U V pair p r u i) s)

  localEnv12 : (p : C) → Sec (T p) → Env12 (Below p)
  localEnv12 p s = makeEnv12 (Below p) (T p)
    (P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv12 : (U : Region) → X → Env12 U
  constEnv12 U x = env12 {U = U} (constEnv11 U x)
    (λ p r u → TypedConstants.constantCell11 U x p u)

  makePair12 : (U : Region) (V : Ambient) → P.TotalProgram12 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv12 U)
  makePair12 U V pair = makeEnv12 U V pair ,
    (λ x i → env12 {U = U}
      (snd (makePair11 U V
        (fst pair , P.lowerProgram12 {U = U} {V = V} {image = fst pair} (snd pair))) x i)
      (λ p r u k → snd (Cell12.comparison U V pair p r u k) x i))

