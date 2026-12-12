{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataPrefixPair15 where

-- Compare two computational presentations of the SAME full normalized
-- environment map using ordinary Identity certificates. The point map and
-- the constant path are retained in both presentations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData15Constants as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation15 as Presentations
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation14 as PriorPresentations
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
    T propT inside X using (Region; Ambient; Sec; Env15; constEnv15; makeEnv15;
      makePair15; Env14; constEnv14; makePair14; lowerEnv15; module P; module Target)
  open E public

  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)
  module Prev = PriorPresentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module Prefix15 (U : Region) (V : Ambient) (pair : P.TotalProgram15 U V) where
    lowerPair : P.TotalProgram14 U V
    lowerPair = fst pair , P.lowerProgram15 {U = U} {V = V} {image = fst pair} (snd pair)

    project : NormalizedMap (Target.const9 V {X = X}) (constEnv15 U) →
      NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)
    project f = (λ s → lowerEnv15 {U = U} (fst f s)) ,
      (λ x i → lowerEnv15 {U = U} (snd f x i))

    leftStart : NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)
    leftStart = project (Pres.leftPair U V pair)
    leftEnd : NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)
    leftEnd = Prev.leftPair U V lowerPair

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec V → Env14 U}
      {B = λ f → (x : X) → constEnv14 U x ≡ f (Target.const9 V {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      Id.identity (snd leftStart) (snd leftEnd) Id.identity

    startIdentity : Id.Identity (project (makePair15 U V pair)) leftStart
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv15 U)}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      project (Pres.actualToLeft U V pair)

    certificate : Id.Identity (project (makePair15 U V pair)) (makePair14 U V lowerPair)
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
        leftIdentity (Id.reverse (Prev.actualToLeft U V lowerPair)))

    comparison : project (makePair15 U V pair) ≡ makePair14 U V lowerPair
    comparison = Right.rightPath certificate
