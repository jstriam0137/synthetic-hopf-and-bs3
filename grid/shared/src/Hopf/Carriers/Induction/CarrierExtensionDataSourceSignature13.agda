{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature13 where

-- Complete normalized source and ambient laws over the independently
-- checked stage13 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourcePair13 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedStrictComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData12 as Programs12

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
      Env12; constEnv12; makePair12; canonicalPair12;
      Env13; constEnv13; restrictEnv13; makeEnv13; makePair13; lowerEnv13;
      makeAmbient13; restrictPair13; makeSource13)
  open E public hiding (makeSource13)
  module P12 = Programs12.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram12)

  abstract
    makeSource13 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram13 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv13 V) (constEnv13 U)
        (makePair13 V W pair) (restrictPair13 {U = U} {V = V} j)
      ≡ makePair13 U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair)
    makeSource13 {U = U} {V = V} j W pair = E.makeSource13 {U = U} {V = V} j W pair
