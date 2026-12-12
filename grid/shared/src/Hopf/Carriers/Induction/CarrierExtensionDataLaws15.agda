{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws15 where

-- Complete normalized source and ambient laws over the independently
-- checked stage15 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature15 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData14 as Programs14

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
      Env14; constEnv14; makePair14; canonicalPair14;
      Env15; constEnv15; restrictEnv15; makeEnv15; makePair15; lowerEnv15;
      makeAmbient15; restrictPair15; makeSource15)
  open E public
  module P14 = Programs14.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram14)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair15 U V (P.canonicalTotal15 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair15)

  module CanonicalAmbient15 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram15 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)}
      (makePair15 U W)
      (P.mapTotal15 {U = U} {V = V} {W = W} j (P.canonicalTotal15 U V propV image))
      (P.canonicalTotal15 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv15 U)
        (canonicalPair15 U V propV image))
      (makeAmbient15 U {V = V} {W = W} j (P.canonicalTotal15 U V propV image))
      (P.totalProp15 U W propW _ _)
  open CanonicalAmbient15 public using () renaming (comparison to canonicalAmbient15)

  module CanonicalSource15 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram15 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)}
      (makePair15 U W)
      (P.restrictTotal15 {U = U} {V = V} {W = W} j (P.canonicalTotal15 V W propW image))
      (P.canonicalTotal15 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv15 V) (constEnv15 U)
        (canonicalPair15 V W propW image) (restrictPair15 {U = U} {V = V} j))
      (makeSource15 {U = U} {V = V} j W (P.canonicalTotal15 V W propW image))
      (P.totalProp15 U W propW _ _)
  open CanonicalSource15 public using () renaming (comparison to canonicalSource15)

  module CanonicalPrefix15 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P14.TotalProgram14 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      (makePair14 U V)
      (image , P.lowerProgram15 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal15 U V propV image)))
      (P.canonicalTotal14 U V propV image)
      (P.totalProp14 U V propV _ _)
  open CanonicalPrefix15 public using () renaming (comparison to canonicalPrefix15)
