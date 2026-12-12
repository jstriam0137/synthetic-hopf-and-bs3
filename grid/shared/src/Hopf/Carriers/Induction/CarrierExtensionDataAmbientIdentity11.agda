{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity11 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage11 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient11 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.InductiveIdentity as Identity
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
      Env11; constEnv11; restrictEnv11; makeEnv11; makePair11; lowerEnv11; makeAmbient11)
  open E public
  module P10 = Programs10.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram10)

  ambientIdentityLine11 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram11 U V) (i : I) → Identity.Identity
      (makeAmbient11 U {V = V} {W = W} j pair i)
      (makePair11 U W (P.mapTotal11 {U = U} {V = V} {W = W} j pair))
  ambientIdentityLine11 U {V = V} {W = W} j pair i = Identity.identity

  ambientIdentity11 : (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram11 U V) → Identity.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv11 U) (makePair11 U V pair))
      (makePair11 U W (P.mapTotal11 {U = U} {V = V} {W = W} j pair))
  ambientIdentity11 U {V = V} {W = W} j pair =
    ambientIdentityLine11 U {V = V} {W = W} j pair i0
