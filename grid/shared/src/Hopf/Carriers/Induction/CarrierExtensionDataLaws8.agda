{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws8 where

-- Complete normalized source and ambient laws over the independently
-- checked stage8 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature8 as Environments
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
      Env8; constEnv8; restrictEnv8; makeEnv8; makePair8; lowerEnv8;
      makeAmbient8; restrictPair8; makeSource8)
  open E public
  module P7 = Programs7.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram7)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair8 U V (P.canonicalTotal8 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair8)

  module CanonicalAmbient8 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram8 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv8 U)}
      (makePair8 U W)
      (P.mapTotal8 {U = U} {V = V} {W = W} j (P.canonicalTotal8 U V propV image))
      (P.canonicalTotal8 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv8 U)
        (canonicalPair8 U V propV image))
      (makeAmbient8 U {V = V} {W = W} j (P.canonicalTotal8 U V propV image))
      (P.totalProp8 U W propW _ _)
  open CanonicalAmbient8 public using () renaming (comparison to canonicalAmbient8)

  module CanonicalSource8 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram8 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv8 U)}
      (makePair8 U W)
      (P.restrictTotal8 {U = U} {V = V} {W = W} j (P.canonicalTotal8 V W propW image))
      (P.canonicalTotal8 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv8 V) (constEnv8 U)
        (canonicalPair8 V W propW image) (restrictPair8 {U = U} {V = V} j))
      (makeSource8 {U = U} {V = V} j W (P.canonicalTotal8 V W propW image))
      (P.totalProp8 U W propW _ _)
  open CanonicalSource8 public using () renaming (comparison to canonicalSource8)

  module CanonicalPrefix8 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P7.TotalProgram7 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv7 U)}
      (makePair7 U V)
      (image , P.lowerProgram8 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal8 U V propV image)))
      (P.canonicalTotal7 U V propV image)
      (P.totalProp7 U V propV _ _)
  open CanonicalPrefix8 public using () renaming (comparison to canonicalPrefix8)
