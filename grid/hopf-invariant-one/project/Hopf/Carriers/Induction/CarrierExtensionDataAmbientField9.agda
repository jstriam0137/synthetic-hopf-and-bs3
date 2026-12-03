{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientField9 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage9 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData9Constants as Environments
import Hopf.Cochains.NeutralPathExport as Paths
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
      Env9; env9; constEnv9; restrictEnv9; makeEnv9; makePair9; lowerEnv9;
      makeAmbient8; Below)
  open E public
  module P8 = Programs8.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram8)

  makeAmbient9 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram9 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X})
      (Target.res9 {U = V} {V = W} j {X = X})
      (constEnv9 U) (makePair9 U V pair)
    ≡ makePair9 U W (P.mapTotal9 {U = U} {V = V} {W = W} j pair)
  makeAmbient9 U {V = V} {W = W} j pair i =
    (λ s → env9
      (fst (makeAmbient8 U {V = V} {W = W} j
        (fst pair , P.lowerProgram9 (snd pair)) i) s)
      (λ p r u k → fst (makeAmbient8 (Below p) {V = V} {W = W} j
        (P.cellProgram9 (snd pair) p r u k) i) s)) ,
    (λ x k → env9
      (snd (makeAmbient8 U {V = V} {W = W} j
        (fst pair , P.lowerProgram9 (snd pair)) i) x k)
      (λ p r u t → snd (makeAmbient8 (Below p) {V = V} {W = W} j
        (P.cellProgram9 (snd pair) p r u t) i) x k))

  restrictPair9 : {U V : Region} → Include U V →
    NormalizedMap (constEnv9 V) (constEnv9 U)
  restrictPair9 {U = U} {V = V} j = restrictEnv9 {U = U} {V = V} j , (λ x → refl)

