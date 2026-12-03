{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws14 where

-- Complete normalized source and ambient laws over the independently
-- checked stage14 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature14 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData13 as Programs13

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
      Env13; constEnv13; makePair13; canonicalPair13;
      Env14; constEnv14; restrictEnv14; makeEnv14; makePair14; lowerEnv14;
      makeAmbient14; restrictPair14; makeSource14)
  open E public
  module P13 = Programs13.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram13)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair14 U V (P.canonicalTotal14 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair14)

  module CanonicalAmbient14 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram14 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)}
      (makePair14 U W)
      (P.mapTotal14 {U = U} {V = V} {W = W} j (P.canonicalTotal14 U V propV image))
      (P.canonicalTotal14 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U)
        (canonicalPair14 U V propV image))
      (makeAmbient14 U {V = V} {W = W} j (P.canonicalTotal14 U V propV image))
      (P.totalProp14 U W propW _ _)
  open CanonicalAmbient14 public using () renaming (comparison to canonicalAmbient14)

  module CanonicalSource14 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram14 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)}
      (makePair14 U W)
      (P.restrictTotal14 {U = U} {V = V} {W = W} j (P.canonicalTotal14 V W propW image))
      (P.canonicalTotal14 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv14 V) (constEnv14 U)
        (canonicalPair14 V W propW image) (restrictPair14 {U = U} {V = V} j))
      (makeSource14 {U = U} {V = V} j W (P.canonicalTotal14 V W propW image))
      (P.totalProp14 U W propW _ _)
  open CanonicalSource14 public using () renaming (comparison to canonicalSource14)

  module CanonicalPrefix14 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P13.TotalProgram13 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)}
      (makePair13 U V)
      (image , P.lowerProgram14 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal14 U V propV image)))
      (P.canonicalTotal13 U V propV image)
      (P.totalProp13 U V propV _ _)
  open CanonicalPrefix14 public using () renaming (comparison to canonicalPrefix14)
