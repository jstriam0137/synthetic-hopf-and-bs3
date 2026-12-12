{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws10 where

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
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature10 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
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
  open E public
  module P9 = Programs9.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram9)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair10 U V (P.canonicalTotal10 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair10)

  module CanonicalAmbient10 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram10 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv10 U)}
      (makePair10 U W)
      (P.mapTotal10 {U = U} {V = V} {W = W} j (P.canonicalTotal10 U V propV image))
      (P.canonicalTotal10 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv10 U)
        (canonicalPair10 U V propV image))
      (makeAmbient10 U {V = V} {W = W} j (P.canonicalTotal10 U V propV image))
      (P.totalProp10 U W propW _ _)
  open CanonicalAmbient10 public using () renaming (comparison to canonicalAmbient10)

  module CanonicalSource10 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram10 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv10 U)}
      (makePair10 U W)
      (P.restrictTotal10 {U = U} {V = V} {W = W} j (P.canonicalTotal10 V W propW image))
      (P.canonicalTotal10 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv10 V) (constEnv10 U)
        (canonicalPair10 V W propW image) (restrictPair10 {U = U} {V = V} j))
      (makeSource10 {U = U} {V = V} j W (P.canonicalTotal10 V W propW image))
      (P.totalProp10 U W propW _ _)
  open CanonicalSource10 public using () renaming (comparison to canonicalSource10)

  module CanonicalPrefix10 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P9.TotalProgram9 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv9 U)}
      (makePair9 U V)
      (image , P.lowerProgram10 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal10 U V propV image)))
      (P.canonicalTotal9 U V propV image)
      (P.totalProp9 U V propV _ _)
  open CanonicalPrefix10 public using () renaming (comparison to canonicalPrefix10)
