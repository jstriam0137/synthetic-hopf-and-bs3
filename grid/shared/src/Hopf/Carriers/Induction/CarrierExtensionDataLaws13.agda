{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws13 where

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
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature13 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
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
  open E public
  module P12 = Programs12.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram12)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair13 U V (P.canonicalTotal13 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair13)

  module CanonicalAmbient13 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram13 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      (makePair13 U W)
      (P.mapTotal13 {U = U} {V = V} {W = W} j (P.canonicalTotal13 U V propV image))
      (P.canonicalTotal13 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U)
        (canonicalPair13 U V propV image))
      (makeAmbient13 U {V = V} {W = W} j (P.canonicalTotal13 U V propV image))
      (P.totalProp13 U W propW _ _)
  open CanonicalAmbient13 public using () renaming (comparison to canonicalAmbient13)

  module CanonicalSource13 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram13 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      (makePair13 U W)
      (P.restrictTotal13 {U = U} {V = V} {W = W} j (P.canonicalTotal13 V W propW image))
      (P.canonicalTotal13 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv13 V) (constEnv13 U)
        (canonicalPair13 V W propW image) (restrictPair13 {U = U} {V = V} j))
      (makeSource13 {U = U} {V = V} j W (P.canonicalTotal13 V W propW image))
      (P.totalProp13 U W propW _ _)
  open CanonicalSource13 public using () renaming (comparison to canonicalSource13)

  module CanonicalPrefix13 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P12.TotalProgram12 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv12 U)}
      (makePair12 U V)
      (image , P.lowerProgram13 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal13 U V propV image)))
      (P.canonicalTotal12 U V propV image)
      (P.totalProp12 U V propV _ _)
  open CanonicalPrefix13 public using () renaming (comparison to canonicalPrefix13)
