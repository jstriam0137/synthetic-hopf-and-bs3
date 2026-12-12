{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSource12 where

-- Complete normalized source and ambient laws over the independently
-- checked stage12 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient12 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedPostComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData11 as Programs11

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
      Env11; constEnv11; makePair11; canonicalPair11;
      Env12; constEnv12; restrictEnv12; makeEnv12; makePair12; lowerEnv12;
      makeAmbient12; restrictPair12)
  open E public
  module P11 = Programs11.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram11)

  module MakeSource12 {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram12 V W) = Composite.Construction
      {X = X} {A = Sec W} {B = Env12 V} {C = Env12 U}
      (Target.const9 W {X = X}) (constEnv12 V)
      (restrictEnv12 {U = U} {V = V} j) (makePair12 V W pair)
  open MakeSource12 public using () renaming (comparison to makeSource12)

