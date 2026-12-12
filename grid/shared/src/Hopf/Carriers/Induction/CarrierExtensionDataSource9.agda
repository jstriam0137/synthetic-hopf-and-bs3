{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSource9 where

-- Complete normalized source and ambient laws over the independently
-- checked stage9 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient9 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedPostComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs8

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
      Env8; constEnv8; makePair8; canonicalPair8;
      Env9; constEnv9; restrictEnv9; makeEnv9; makePair9; lowerEnv9;
      makeAmbient9; restrictPair9)
  open E public
  module P8 = Programs8.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram8)

  module MakeSource9 {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram9 V W) = Composite.Construction
      {X = X} {A = Sec W} {B = Env9 V} {C = Env9 U}
      (Target.const9 W {X = X}) (constEnv9 V)
      (restrictEnv9 {U = U} {V = V} j) (makePair9 V W pair)
  open MakeSource9 public using () renaming (comparison to makeSource9)

