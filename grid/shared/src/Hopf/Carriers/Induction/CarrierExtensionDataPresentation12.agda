{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataPresentation12 where

-- Compare two computational presentations of the SAME full normalized
-- environment map using ordinary Identity certificates. The point map and
-- the constant path are retained in both presentations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData12Constants as Environments
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Foundations.InductiveIdentityPathOrientation as Orientations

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
  (X : Type ℓ) where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (Region; Ambient; Sec; Env12; constEnv12; makeEnv12;
      makePair12; module P; module Target)
  open E public

  leftPair : (U : Region) (V : Ambient) → P.TotalProgram12 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv12 U)
  leftPair = makePair12

  actualToLeft : (U : Region) (V : Ambient) (pair : P.TotalProgram12 U V) →
    Id.Identity (makePair12 U V pair) (leftPair U V pair)
  actualToLeft U V pair = Id.identity
