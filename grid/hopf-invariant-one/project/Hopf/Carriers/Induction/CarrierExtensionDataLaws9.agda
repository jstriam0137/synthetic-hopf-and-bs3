{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws9 where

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
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature9 as Environments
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
      Env9; constEnv9; restrictEnv9; makeEnv9; makePair9; lowerEnv9;
      makeAmbient9; restrictPair9; makeSource9)
  open E public
  module P8 = Programs8.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram8)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair9 U V (P.canonicalTotal9 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair9)

  module CanonicalAmbient9 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram9 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv9 U)}
      (makePair9 U W)
      (P.mapTotal9 {U = U} {V = V} {W = W} j (P.canonicalTotal9 U V propV image))
      (P.canonicalTotal9 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv9 U)
        (canonicalPair9 U V propV image))
      (makeAmbient9 U {V = V} {W = W} j (P.canonicalTotal9 U V propV image))
      (P.totalProp9 U W propW _ _)
  open CanonicalAmbient9 public using () renaming (comparison to canonicalAmbient9)

  module CanonicalSource9 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram9 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv9 U)}
      (makePair9 U W)
      (P.restrictTotal9 {U = U} {V = V} {W = W} j (P.canonicalTotal9 V W propW image))
      (P.canonicalTotal9 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv9 V) (constEnv9 U)
        (canonicalPair9 V W propW image) (restrictPair9 {U = U} {V = V} j))
      (makeSource9 {U = U} {V = V} j W (P.canonicalTotal9 V W propW image))
      (P.totalProp9 U W propW _ _)
  open CanonicalSource9 public using () renaming (comparison to canonicalSource9)

  module CanonicalPrefix9 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P8.TotalProgram8 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv8 U)}
      (makePair8 U V)
      (image , P.lowerProgram9 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal9 U V propV image)))
      (P.canonicalTotal8 U V propV image)
      (P.totalProp8 U V propV _ _)
  open CanonicalPrefix9 public using () renaming (comparison to canonicalPrefix9)
