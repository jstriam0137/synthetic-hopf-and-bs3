{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature15 where

-- Complete normalized source and ambient laws over the independently
-- checked stage15 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourcePair15 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedStrictComposite as Composite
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
      Env15; constEnv15; restrictEnv15; makeEnv15; makePair15; lowerEnv15;
      makeAmbient15; restrictPair15; makeSource15)
  open E public hiding (makeSource15)
  module P14 = Programs14.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram14)

  abstract
    makeSource15 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram15 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv15 V) (constEnv15 U)
        (makePair15 V W pair) (restrictPair15 {U = U} {V = V} j)
      ≡ makePair15 U W (P.restrictTotal15 {U = U} {V = V} {W = W} j pair)
    makeSource15 {U = U} {V = V} j W pair = E.makeSource15 {U = U} {V = V} j W pair
