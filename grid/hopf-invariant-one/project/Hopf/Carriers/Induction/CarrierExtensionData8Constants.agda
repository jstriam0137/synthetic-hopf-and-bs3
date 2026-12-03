{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData8Constants where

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
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths

import Hopf.Carriers.Induction.CarrierExtensionData7 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env7; at7; restrictEnv7; makeEnv7; localEnv7; constEnv7; makePair7; makeAmbient7; makeSource7; canonicalPair7)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram8; canonicalTotal8; mapTotal8; restrictTotal8; totalProp8; lowerProgram8; cellProgram8; totalProp7; canonicalTotal7)

  EnvironmentLayer8 : (U : Region) → Env7 U → Type ℓ
  EnvironmentLayer8 U lower = (p : C) → rank p ≡ 7 → (u : Certificate U p) →
    restrictEnv7 (P.includeFaces u) lower
    ≡ localEnv7 p (at7 lower p (u p (ident p)))

  Env8 : Region → Type ℓ
  Env8 U = Σ (Env7 U) (EnvironmentLayer8 U)
  env8 : {U : Region} (lower : Env7 U) → EnvironmentLayer8 U lower → Env8 U
  env8 lower cells = lower , cells
  lowerEnv8 : {U : Region} → Env8 U → Env7 U
  lowerEnv8 = fst
  pathEnv8 : {U : Region} (environment : Env8 U) →
    EnvironmentLayer8 U (lowerEnv8 environment)
  pathEnv8 = snd

  at8 : {U : Region} → Env8 U → (p : C) → U p → Sec (T p)
  at8 {U = U} e = at7 {U = U} (lowerEnv8 {U = U} e)

  restrictEnv8 : {U V : Region} → Include U V → Env8 V → Env8 U
  restrictEnv8 {U = U} {V = V} j e = env8 {U = U}
    (restrictEnv7 {U = U} {V = V} j (lowerEnv8 {U = V} e))
    (λ p r u → pathEnv8 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv8 : (U : Region) (V : Ambient) → P.TotalProgram8 U V → Sec V → Env8 U
  makeEnv8 U V pair s = env8 {U = U}
    (makeEnv7 U V (fst pair , P.lowerProgram8 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv7 (Below p) V program s)
      (P.cellProgram8 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  localEnv8 : (p : C) → Sec (T p) → Env8 (Below p)
  localEnv8 p s = makeEnv8 (Below p) (T p)
    (P.canonicalTotal8 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv8 : (U : Region) → X → Env8 U
  constEnv8 U x = env8 {U = U} (constEnv7 U x) (λ p r u → refl)

  makePair8 : (U : Region) (V : Ambient) → P.TotalProgram8 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv8 U)
  makePair8 U V pair = makeEnv8 U V pair , (λ x → refl)

