{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourcePair13 where

-- Complete normalized source and ambient laws over the independently
-- checked stage13 core. Direct path operations are exported from neutral
-- helpers, so the large environment type is not re-elaborated per alias.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient13 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedPostComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData12 as Programs12
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity13 as SourceIdentity
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation13 as Presentations
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Foundations.InductiveIdentityRight as Right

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
      Env12; constEnv12; makePair12; canonicalPair12;
      Env13; constEnv13; restrictEnv13; makeEnv13; makePair13; lowerEnv13;
      makeAmbient13; restrictPair13)
  open E public
  module P12 = Programs12.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram12)

  module SI = SourceIdentity.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity13)
  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module MakeSource13 {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram13 V W) where
    module Comp = Composite.Construction
      {X = X} {A = Sec W} {B = Env13 V} {C = Env13 U}
      (Target.const9 W {X = X}) (constEnv13 V)
      (restrictEnv13 {U = U} {V = V} j) (makePair13 V W pair)

    post : NormalizedMap (Target.const9 W {X = X}) (constEnv13 V) →
      NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    post f = (λ s → restrictEnv13 {U = U} {V = V} j (fst f s)) ,
      (λ x i → restrictEnv13 {U = U} {V = V} j (snd f x i))

    leftStart : NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    leftStart = post (Pres.leftPair V W pair)
    leftEnd : NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    leftEnd = Pres.leftPair U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair)

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec W → Env13 U}
      {B = λ f → (x : X) → constEnv13 U x ≡ f (Target.const9 W {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      (SI.sourceIdentity13 {U = U} {V = V} j W pair)
      (snd leftStart) (snd leftEnd) Id.identity

    startIdentity : Id.Identity Comp.post leftStart
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv13 V)}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      post (Pres.actualToLeft V W pair)

    certificate : Id.Identity Comp.post
      (makePair13 U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
        leftIdentity (Id.reverse (Pres.actualToLeft U W
          (P.restrictTotal13 {U = U} {V = V} {W = W} j pair))))

    comparison : composeNormalized (Target.const9 W {X = X})
      (constEnv13 V) (constEnv13 U) (makePair13 V W pair)
      (restrictPair13 {U = U} {V = V} j)
      ≡ makePair13 U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair)
    comparison = Id.cast
      (λ end → composeNormalized (Target.const9 W {X = X})
        (constEnv13 V) (constEnv13 U) (makePair13 V W pair)
        (restrictPair13 {U = U} {V = V} j) ≡ end)
      certificate Comp.comparison

  open MakeSource13 public using () renaming (comparison to makeSource13)
