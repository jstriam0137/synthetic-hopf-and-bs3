{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity10 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage10 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient10 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Carriers.Induction.CarrierRestrictionData9 as Programs9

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
      Env9; constEnv9; makePair9; canonicalPair9;
      Env10; constEnv10; restrictEnv10; makeEnv10; makePair10; lowerEnv10; makeAmbient10)
  open E public
  module P9 = Programs9.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram9)

  sourceIdentity10 : {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram10 V W) → Identity.Identity
      (λ s → restrictEnv10 {U = U} {V = V} j (makeEnv10 V W pair s))
      (makeEnv10 U W (P.restrictTotal10 {U = U} {V = V} {W = W} j pair))
  sourceIdentity10 {U = U} {V = V} j W pair = Identity.identity
