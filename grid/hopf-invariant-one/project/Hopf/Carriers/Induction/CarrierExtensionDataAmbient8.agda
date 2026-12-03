{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbient8 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage8 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData8Constants as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData7 as Programs7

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
      Env7; constEnv7; makePair7; canonicalPair7;
      Env8; constEnv8; restrictEnv8; makeEnv8; makePair8; lowerEnv8)
  open E public
  module P7 = Programs7.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram7)

  makeAmbient8 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram8 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X})
      (Target.res9 {U = V} {V = W} j {X = X})
      (constEnv8 U) (makePair8 U V pair)
    ≡ makePair8 U W (P.mapTotal8 {U = U} {V = V} {W = W} j pair)
  makeAmbient8 U {V = V} {W = W} j pair = refl

  restrictPair8 : {U V : Region} → Include U V →
    NormalizedMap (constEnv8 V) (constEnv8 U)
  restrictPair8 {U = U} {V = V} j = restrictEnv8 {U = U} {V = V} j , (λ x → refl)

