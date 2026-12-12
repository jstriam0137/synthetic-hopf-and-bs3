{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature11 where

-- Complete normalized source and ambient laws over the independently
-- checked stage11 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSource11 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedStrictComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData10 as Programs10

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
      Env10; constEnv10; makePair10; canonicalPair10;
      Env11; constEnv11; restrictEnv11; makeEnv11; makePair11; lowerEnv11;
      makeAmbient11; restrictPair11; makeSource11)
  open E public hiding (makeSource11)
  module P10 = Programs10.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram10)

  abstract
    makeSource11 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram11 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv11 V) (constEnv11 U)
        (makePair11 V W pair) (restrictPair11 {U = U} {V = V} j)
      ≡ makePair11 U W (P.restrictTotal11 {U = U} {V = V} {W = W} j pair)
    makeSource11 {U = U} {V = V} j W pair = E.makeSource11 {U = U} {V = V} j W pair
