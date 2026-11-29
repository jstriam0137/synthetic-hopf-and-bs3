{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature10 where

-- Complete normalized source and ambient laws over the independently
-- checked stage10 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSource10 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedStrictComposite as Composite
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
      Env10; constEnv10; restrictEnv10; makeEnv10; makePair10; lowerEnv10;
      makeAmbient10; restrictPair10; makeSource10)
  open E public hiding (makeSource10)
  module P9 = Programs9.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram9)

  abstract
    makeSource10 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram10 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv10 V) (constEnv10 U)
        (makePair10 V W pair) (restrictPair10 {U = U} {V = V} j)
      ≡ makePair10 U W (P.restrictTotal10 {U = U} {V = V} {W = W} j pair)
    makeSource10 {U = U} {V = V} j W pair = E.makeSource10 {U = U} {V = V} j W pair
