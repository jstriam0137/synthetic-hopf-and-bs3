{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientPair13 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage13 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData13Constants as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation13 as Presentations
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData12 as Programs12
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities12 as ProgramIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity12 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity12 as AmbientIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell12 as NormalizedCells
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Foundations.InductiveIdentityPathMap as Operations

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
      Env13; env13; constEnv13; restrictEnv13; makeEnv13; makePair13; lowerEnv13;
      makeAmbient12; makeEnv12; localEnv12; restrictEnv12; at12; Below; Certificate)
  open E public
  module P12 = Programs12.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram12; mapTotal12; restrictTotal12; cellInclusion; includeFaces;
      canonicalTotal12; insideImage)

  module IP = ProgramIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingRestriction12; mappingComposition12)
  module IS = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity12)
  module IA = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity12)

  module NC = NormalizedCells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Restricted)

  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module Ambient13 (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram13 U V) where
    lowerPair : P12.TotalProgram12 U V
    lowerPair = fst pair , P.lowerProgram13 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P12.TotalProgram12 R V →
      NormalizedMap (Target.const9 W {X = X}) (constEnv12 R)
    action i R program = Right.rightPath (IA.ambientIdentity12 R {V = V} {W = W} j program) i

    source : (p : C) (u : Certificate U p) → P12.TotalProgram12 (Below p) V
    source p u = P12.restrictTotal12 {U = Below p} {V = U} {W = V}
      (P12.includeFaces {U = U} {p = p} u) lowerPair

    localPair : (p : C) → P12.TotalProgram12 (Below p) (T p)
    localPair p = P12.canonicalTotal12 (Below p) (T p) (propT p) (P12.insideImage p)

    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P12.cellInclusion {U = U} {V = V} (fst pair) {p = p} u

    fusedInclusion : (p : C) (u : Certificate U p) → Inc (T p) W
    fusedInclusion p u d t = j d (inclusion p u d t)

    target : (p : C) (u : Certificate U p) → P12.TotalProgram12 (Below p) V
    target p u = P12.mapTotal12 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (NC.Restricted.normalized {U = Below p} {V = U}
          (P12.includeFaces {U = U} {p = p} u) W
          (P12.mapTotal12 {U = U} {V = V} {W = W} j lowerPair))
    sourceIdentity i p u = IdComp.compose
      (Id.apply (makePair12 (Below p) W)
        (IP.mappingRestriction12 {U = Below p} {V = U} {W = V} {Z = W}
          (P12.includeFaces {U = U} {p = p} u) j lowerPair))
      (Id.reverse (NC.Restricted.certificate {U = Below p} {V = U}
        (P12.includeFaces {U = U} {p = p} u) W
        (P12.mapTotal12 {U = U} {V = V} {W = W} j lowerPair)))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
          (constEnv12 (Below p)) (makePair12 (Below p) (T p) (localPair p)))
    targetIdentity i p u = IdComp.compose
      (Id.apply (makePair12 (Below p) W)
        (IP.mappingComposition12 {U = Below p} {V = T p} {W = V} {Z = W}
          (inclusion p u) j (localPair p)))
      (Id.reverse (IA.ambientIdentity12 (Below p) {V = T p} {W = W}
        (fusedInclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P12.TotalProgram12 (Below p) V}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv12 (Below p))}
      (action i (Below p)) (source p u) (target p u)
      (NC.Restricted.normalized {U = Below p} {V = U}
        (P12.includeFaces {U = U} {p = p} u) W
        (P12.mapTotal12 {U = U} {V = V} {W = W} j lowerPair))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
        (constEnv12 (Below p)) (makePair12 (Below p) (T p) (localPair p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    pointLine : (i : I) → Sec W → Env13 U
    pointLine i s = env13 {U = U} (fst (action i U lowerPair) s)
      (λ p r u k → fst (Cell.mapPath i p u
        (P.cellProgram13 {U = U} {V = V} {image = fst pair} (snd pair) p r u) k) s)

    leftStart : NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    leftStart = strictPrecomposeNormalized (Target.const9 W {X = X})
      (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U)
      (Pres.leftPair U V pair)

    leftEnd : NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    leftEnd = Pres.leftPair U W (P.mapTotal13 {U = U} {V = V} {W = W} j pair)

    pointComparison : fst leftStart ≡ fst leftEnd
    pointComparison i = pointLine i

    pointIdentityLine : (i : I) → Id.Identity (pointComparison i) (fst leftEnd)
    pointIdentityLine i = Id.identity {A = Sec W → Env13 U} {x = fst leftEnd}

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec W → Env13 U}
      {B = λ f → (x : X) → constEnv13 U x ≡ f (Target.const9 W {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      (pointIdentityLine i0) (snd leftStart) (snd leftEnd)
      Id.identity

    startIdentity : Id.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U)
        (makePair13 U V pair))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U)
        (Pres.leftPair U V pair))
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv13 U)}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U))
      (Pres.actualToLeft U V pair)

    certificate : Id.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv13 U)
        (makePair13 U V pair))
      (makePair13 U W (P.mapTotal13 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)}
        leftIdentity (Id.reverse (Pres.actualToLeft U W
          (P.mapTotal13 {U = U} {V = V} {W = W} j pair))))

    comparison :
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv13 U) (makePair13 U V pair)
      ≡ makePair13 U W (P.mapTotal13 {U = U} {V = V} {W = W} j pair)
    comparison = Right.rightPath certificate

  open Ambient13 public using () renaming (comparison to makeAmbient13)

  restrictPair13 : {U V : Region} → Include U V →
    NormalizedMap (constEnv13 V) (constEnv13 U)
  restrictPair13 {U = U} {V = V} j = restrictEnv13 {U = U} {V = V} j , (λ x → refl)
