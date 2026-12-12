{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataPresentation14 where

-- Compare two computational presentations of the SAME full normalized
-- environment map using ordinary Identity certificates. The point map and
-- the constant path are retained in both presentations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData14Constants as Environments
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
    T propT inside X using (Region; Ambient; Sec; Env14; constEnv14; makeEnv14;
      makePair14; module P; module Target)
  open E public

  module Presentation (U : Region) (V : Ambient) (pair : P.TotalProgram14 U V) where
    normalIdentityLine : (x : X) (i : I) → Id.Identity
      (snd (makePair14 U V pair) x i)
      (makeEnv14 U V pair (Target.const9 V {X = X} x))
    normalIdentityLine x i = Id.identity

    normalIdentity : (x : X) → Id.Identity (constEnv14 U x)
      (makeEnv14 U V pair (Target.const9 V {X = X} x))
    normalIdentity x = normalIdentityLine x i0

    module Orientation = Orientations.Normalized (Target.const9 V {X = X})
      (constEnv14 U) (makeEnv14 U V pair) normalIdentity

    normalizationIsRight : Id.Identity (snd (makePair14 U V pair))
      (λ x → Right.rightPath (normalIdentity x))
    normalizationIsRight = Id.identity

    actualRight : Id.Identity (makePair14 U V pair) Orientation.rightNormalized
    actualRight = Id.apply
      {A = (x : X) → constEnv14 U x ≡ makeEnv14 U V pair (Target.const9 V {X = X} x)}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      {x = snd (makePair14 U V pair)}
      {y = λ x → Right.rightPath (normalIdentity x)}
      (λ keep → makeEnv14 U V pair , keep) normalizationIsRight

    orientationIdentityLine : (i : I) → Id.Identity
      Orientation.leftNormalized (Orientation.comparison i)
    orientationIdentityLine i = Id.identity

    orientationIdentity : Id.Identity Orientation.leftNormalized Orientation.rightNormalized
    orientationIdentity = orientationIdentityLine i1

    actualToLeft : Id.Identity (makePair14 U V pair) Orientation.leftNormalized
    actualToLeft = IdComp.compose
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      {a = makePair14 U V pair} {b = Orientation.rightNormalized}
      {c = Orientation.leftNormalized}
      actualRight (Id.reverse orientationIdentity)

    leftPair : NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)
    leftPair = Orientation.leftNormalized

  open Presentation public using (actualToLeft; leftPair)
