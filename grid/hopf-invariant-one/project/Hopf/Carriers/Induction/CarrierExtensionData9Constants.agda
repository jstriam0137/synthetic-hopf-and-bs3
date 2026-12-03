{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData9Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData9 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths

import Hopf.Carriers.Induction.CarrierExtensionData8 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env8; at8; restrictEnv8; makeEnv8; localEnv8; constEnv8; makePair8; makeAmbient8; makeSource8; canonicalPair8)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram9; canonicalTotal9; mapTotal9; restrictTotal9; totalProp9; lowerProgram9; cellProgram9; totalProp8; canonicalTotal8)

  EnvironmentLayer9 : (U : Region) → Env8 U → Type ℓ
  EnvironmentLayer9 U lower = (p : C) → rank p ≡ 8 → (u : Certificate U p) →
    restrictEnv8 (P.includeFaces u) lower
    ≡ localEnv8 p (at8 lower p (u p (ident p)))

  Env9 : Region → Type ℓ
  Env9 U = Σ (Env8 U) (EnvironmentLayer9 U)
  env9 : {U : Region} (lower : Env8 U) → EnvironmentLayer9 U lower → Env9 U
  env9 lower cells = lower , cells
  lowerEnv9 : {U : Region} → Env9 U → Env8 U
  lowerEnv9 = fst
  pathEnv9 : {U : Region} (environment : Env9 U) →
    EnvironmentLayer9 U (lowerEnv9 environment)
  pathEnv9 = snd

  at9 : {U : Region} → Env9 U → (p : C) → U p → Sec (T p)
  at9 {U = U} e = at8 {U = U} (lowerEnv9 {U = U} e)

  restrictEnv9 : {U V : Region} → Include U V → Env9 V → Env9 U
  restrictEnv9 {U = U} {V = V} j e = env9 {U = U}
    (restrictEnv8 {U = U} {V = V} j (lowerEnv9 {U = V} e))
    (λ p r u → pathEnv9 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv9 : (U : Region) (V : Ambient) → P.TotalProgram9 U V → Sec V → Env9 U
  makeEnv9 U V pair s = env9 {U = U}
    (makeEnv8 U V (fst pair , P.lowerProgram9 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv8 (Below p) V program s)
      (P.cellProgram9 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  localEnv9 : (p : C) → Sec (T p) → Env9 (Below p)
  localEnv9 p s = makeEnv9 (Below p) (T p)
    (P.canonicalTotal9 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv9 : (U : Region) → X → Env9 U
  constEnv9 U x = env9 {U = U} (constEnv8 U x) (λ p r u → refl)

  makePair9 : (U : Region) (V : Ambient) → P.TotalProgram9 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv9 U)
  makePair9 U V pair = makeEnv9 U V pair , (λ x → refl)

