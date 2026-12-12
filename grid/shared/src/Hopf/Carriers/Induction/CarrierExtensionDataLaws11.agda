{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLaws11 where

-- Complete normalized source and ambient laws over the independently
-- checked stage11 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataSourceSignature11 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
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
      Env11; constEnv11; restrictEnv11; makeEnv11; makePair11; lowerEnv11;
      makeAmbient11; restrictPair11; makeSource11)
  open E public
  module P10 = Programs10.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram10)

  module Canonical (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) where
    pair = makePair11 U V (P.canonicalTotal11 U V propV image)
  open Canonical public using () renaming (pair to canonicalPair11)

  module CanonicalAmbient11 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Through
      {A = P.TotalProgram11 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv11 U)}
      (makePair11 U W)
      (P.mapTotal11 {U = U} {V = V} {W = W} j (P.canonicalTotal11 U V propV image))
      (P.canonicalTotal11 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv11 U)
        (canonicalPair11 U V propV image))
      (makeAmbient11 U {V = V} {W = W} j (P.canonicalTotal11 U V propV image))
      (P.totalProp11 U W propW _ _)
  open CanonicalAmbient11 public using () renaming (comparison to canonicalAmbient11)

  module CanonicalSource11 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram11 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv11 U)}
      (makePair11 U W)
      (P.restrictTotal11 {U = U} {V = V} {W = W} j (P.canonicalTotal11 V W propW image))
      (P.canonicalTotal11 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv11 V) (constEnv11 U)
        (canonicalPair11 V W propW image) (restrictPair11 {U = U} {V = V} j))
      (makeSource11 {U = U} {V = V} j W (P.canonicalTotal11 V W propW image))
      (P.totalProp11 U W propW _ _)
  open CanonicalSource11 public using () renaming (comparison to canonicalSource11)

  module CanonicalPrefix11 (U : Region) (V : Ambient)
    (propV : (d : D) → isProp (V d)) (image : Image U V) =
    Paths.Congruence
      {A = P10.TotalProgram10 U V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv10 U)}
      (makePair10 U V)
      (image , P.lowerProgram11 {U = U} {V = V} {image = image}
        (snd (P.canonicalTotal11 U V propV image)))
      (P.canonicalTotal10 U V propV image)
      (P.totalProp10 U V propV _ _)
  open CanonicalPrefix11 public using () renaming (comparison to canonicalPrefix11)
