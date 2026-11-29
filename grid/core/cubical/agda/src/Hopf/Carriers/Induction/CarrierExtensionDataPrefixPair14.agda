{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataPrefixPair14 where

-- Compare two computational presentations of the SAME full normalized
-- environment map using ordinary Identity certificates. The point map and
-- the constant path are retained in both presentations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData14Constants as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation14 as Presentations
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation13 as PriorPresentations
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
      makePair14; Env13; constEnv13; makePair13; lowerEnv14; module P; module Target)
  open E public

  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)
  module Prev = PriorPresentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module Prefix14 (U : Region) (V : Ambient) (pair : P.TotalProgram14 U V) where
    lowerPair : P.TotalProgram13 U V
    lowerPair = fst pair , P.lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair)

    project : NormalizedMap (Target.const9 V {X = X}) (constEnv14 U) →
      NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)
    project f = (λ s → lowerEnv14 {U = U} (fst f s)) ,
      (λ x i → lowerEnv14 {U = U} (snd f x i))

    leftStart : NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)
    leftStart = project (Pres.leftPair U V pair)
    leftEnd : NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)
    leftEnd = Prev.leftPair U V lowerPair

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec V → Env13 U}
      {B = λ f → (x : X) → constEnv13 U x ≡ f (Target.const9 V {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      Id.identity (snd leftStart) (snd leftEnd) Id.identity

    startIdentity : Id.Identity (project (makePair14 U V pair)) leftStart
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)}
      project (Pres.actualToLeft U V pair)

    certificate : Id.Identity (project (makePair14 U V pair)) (makePair13 U V lowerPair)
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)}
        leftIdentity (Id.reverse (Prev.actualToLeft U V lowerPair)))

    comparison : project (makePair14 U V pair) ≡ makePair13 U V lowerPair
    comparison = Right.rightPath certificate
