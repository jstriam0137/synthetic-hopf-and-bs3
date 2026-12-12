{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData10Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData10 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierExtensionDataCellInterface9 as Cells

import Hopf.Carriers.Induction.CarrierExtensionData9 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env9; at9; restrictEnv9; makeEnv9; localEnv9; constEnv9; makePair9; makeAmbient9; makeSource9; canonicalPair9)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram10; canonicalTotal10; mapTotal10; restrictTotal10; totalProp10; lowerProgram10; cellProgram10; totalProp9; canonicalTotal9)

  module TypedCells = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (makeCell9)

  EnvironmentLayer10 : (U : Region) → Env9 U → Type ℓ
  EnvironmentLayer10 U lower = (p : C) → rank p ≡ 9 → (u : Certificate U p) →
    restrictEnv9 (P.includeFaces u) lower
    ≡ localEnv9 p (at9 lower p (u p (ident p)))

  Env10 : Region → Type ℓ
  Env10 U = Σ (Env9 U) (EnvironmentLayer10 U)
  env10 : {U : Region} (lower : Env9 U) → EnvironmentLayer10 U lower → Env10 U
  env10 lower cells = lower , cells
  lowerEnv10 : {U : Region} → Env10 U → Env9 U
  lowerEnv10 = fst
  pathEnv10 : {U : Region} (environment : Env10 U) →
    EnvironmentLayer10 U (lowerEnv10 environment)
  pathEnv10 = snd

  at10 : {U : Region} → Env10 U → (p : C) → U p → Sec (T p)
  at10 {U = U} e = at9 {U = U} (lowerEnv10 {U = U} e)

  restrictEnv10 : {U V : Region} → Include U V → Env10 V → Env10 U
  restrictEnv10 {U = U} {V = V} j e = env10 {U = U}
    (restrictEnv9 {U = U} {V = V} j (lowerEnv10 {U = V} e))
    (λ p r u → pathEnv10 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv10 : (U : Region) (V : Ambient) → P.TotalProgram10 U V → Sec V → Env10 U
  makeEnv10 U V pair s = env10 {U = U}
    (makeEnv9 U V (fst pair , P.lowerProgram10 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u → TypedCells.makeCell9 U V
      (fst pair , P.lowerProgram10 {U = U} {V = V} {image = fst pair} (snd pair))
      p u s (P.cellProgram10 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  localEnv10 : (p : C) → Sec (T p) → Env10 (Below p)
  localEnv10 p s = makeEnv10 (Below p) (T p)
    (P.canonicalTotal10 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv10 : (U : Region) → X → Env10 U
  constEnv10 U x = env10 {U = U} (constEnv9 U x) (λ p r u → refl)

  makePair10 : (U : Region) (V : Ambient) → P.TotalProgram10 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv10 U)
  makePair10 U V pair = makeEnv10 U V pair , (λ x → refl)

