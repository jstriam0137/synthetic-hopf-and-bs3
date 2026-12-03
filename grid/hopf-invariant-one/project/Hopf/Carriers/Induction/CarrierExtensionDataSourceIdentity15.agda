{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity15 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage15 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient15 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Carriers.Induction.CarrierRestrictionData14 as Programs14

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
      Env14; constEnv14; makePair14; canonicalPair14;
      Env15; constEnv15; restrictEnv15; makeEnv15; makePair15; lowerEnv15; makeAmbient15)
  open E public
  module P14 = Programs14.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram14)

  sourceIdentity15 : {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram15 V W) → Identity.Identity
      (λ s → restrictEnv15 {U = U} {V = V} j (makeEnv15 V W pair s))
      (makeEnv15 U W (P.restrictTotal15 {U = U} {V = V} {W = W} j pair))
  sourceIdentity15 {U = U} {V = V} j W pair = Identity.identity
