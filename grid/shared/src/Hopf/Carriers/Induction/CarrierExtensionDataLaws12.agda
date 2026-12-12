{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws12 where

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
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature12 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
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
      makeAmbient12; restrictPair12; makeSource12)
  open E public
  module P11 = Programs11.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram11)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair12 U V (P.canonicalTotal12 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair12)

  module CanonicalAmbient12 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram12 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv12 U)}
      (makePair12 U W)
      (P.mapTotal12 {U = U} {V = V} {W = W} j (P.canonicalTotal12 U V propV image))
      (P.canonicalTotal12 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv12 U)
        (canonicalPair12 U V propV image))
      (makeAmbient12 U {V = V} {W = W} j (P.canonicalTotal12 U V propV image))
      (P.totalProp12 U W propW _ _)
  open CanonicalAmbient12 public using () renaming (comparison to canonicalAmbient12)

  module CanonicalSource12 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram12 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv12 U)}
      (makePair12 U W)
      (P.restrictTotal12 {U = U} {V = V} {W = W} j (P.canonicalTotal12 V W propW image))
      (P.canonicalTotal12 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv12 V) (constEnv12 U)
        (canonicalPair12 V W propW image) (restrictPair12 {U = U} {V = V} j))
      (makeSource12 {U = U} {V = V} j W (P.canonicalTotal12 V W propW image))
      (P.totalProp12 U W propW _ _)
  open CanonicalSource12 public using () renaming (comparison to canonicalSource12)

  module CanonicalPrefix12 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P11.TotalProgram11 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv11 U)}
      (makePair11 U V)
      (image , P.lowerProgram12 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal12 U V propV image)))
      (P.canonicalTotal11 U V propV image)
      (P.totalProp11 U V propV _ _)
  open CanonicalPrefix12 public using () renaming (comparison to canonicalPrefix12)
