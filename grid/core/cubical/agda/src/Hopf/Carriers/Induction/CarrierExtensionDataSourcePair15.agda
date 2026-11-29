{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataSourcePair15 where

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
import Hopf.Carriers.Induction.CarrierExtensionDataAmbient15 as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Foundations.NormalizedPostComposite as Composite
import Hopf.Carriers.Induction.CarrierRestrictionData14 as Programs14
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity15 as SourceIdentity
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation15 as Presentations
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
      Env14; constEnv14; makePair14; canonicalPair14;
      Env15; constEnv15; restrictEnv15; makeEnv15; makePair15; lowerEnv15;
      makeAmbient15; restrictPair15)
  open E public
  module P14 = Programs14.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram14)

  module SI = SourceIdentity.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity15)
  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module MakeSource15 {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram15 V W) where
    module Comp = Composite.Construction
      {X = X} {A = Sec W} {B = Env15 V} {C = Env15 U}
      (Target.const9 W {X = X}) (constEnv15 V)
      (restrictEnv15 {U = U} {V = V} j) (makePair15 V W pair)

    post : NormalizedMap (Target.const9 W {X = X}) (constEnv15 V) →
      NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)
    post f = (λ s → restrictEnv15 {U = U} {V = V} j (fst f s)) ,
      (λ x i → restrictEnv15 {U = U} {V = V} j (snd f x i))

    leftStart : NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)
    leftStart = post (Pres.leftPair V W pair)
    leftEnd : NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)
    leftEnd = Pres.leftPair U W (P.restrictTotal15 {U = U} {V = V} {W = W} j pair)

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec W → Env15 U}
      {B = λ f → (x : X) → constEnv15 U x ≡ f (Target.const9 W {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      (SI.sourceIdentity15 {U = U} {V = V} j W pair)
      (snd leftStart) (snd leftEnd) Id.identity

    startIdentity : Id.Identity Comp.post leftStart
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv15 V)}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)}
      post (Pres.actualToLeft V W pair)

    certificate : Id.Identity Comp.post
      (makePair15 U W (P.restrictTotal15 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 W {X = X}) (constEnv15 U)}
        leftIdentity (Id.reverse (Pres.actualToLeft U W
          (P.restrictTotal15 {U = U} {V = V} {W = W} j pair))))

    comparison : composeNormalized (Target.const9 W {X = X})
      (constEnv15 V) (constEnv15 U) (makePair15 V W pair)
      (restrictPair15 {U = U} {V = V} j)
      ≡ makePair15 U W (P.restrictTotal15 {U = U} {V = V} {W = W} j pair)
    comparison = Id.cast
      (λ end → composeNormalized (Target.const9 W {X = X})
        (constEnv15 V) (constEnv15 U) (makePair15 V W pair)
        (restrictPair15 {U = U} {V = V} j) ≡ end)
      certificate Comp.comparison

  open MakeSource15 public using () renaming (comparison to makeSource15)
