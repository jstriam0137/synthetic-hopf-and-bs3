{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientPair14 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage14 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData14Constants as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation14 as Presentations
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData13 as Programs13
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities13 as ProgramIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity13 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity13 as AmbientIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell13 as NormalizedCells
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
      Env13; constEnv13; makePair13; canonicalPair13;
      Env14; env14; constEnv14; restrictEnv14; makeEnv14; makePair14; lowerEnv14;
      makeAmbient13; makeEnv13; localEnv13; restrictEnv13; at13; Below; Certificate)
  open E public
  module P13 = Programs13.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram13; mapTotal13; restrictTotal13; cellInclusion; includeFaces;
      canonicalTotal13; insideImage)

  module IP = ProgramIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingRestriction13; mappingComposition13)
  module IS = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity13)
  module IA = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity13)

  module NC = NormalizedCells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Restricted)

  module Pres = Presentations.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair; actualToLeft)

  module Ambient14 (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram14 U V) where
    lowerPair : P13.TotalProgram13 U V
    lowerPair = fst pair , P.lowerProgram14 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P13.TotalProgram13 R V →
      NormalizedMap (Target.const9 W {X = X}) (constEnv13 R)
    action i R program = Right.rightPath (IA.ambientIdentity13 R {V = V} {W = W} j program) i

    source : (p : C) (u : Certificate U p) → P13.TotalProgram13 (Below p) V
    source p u = P13.restrictTotal13 {U = Below p} {V = U} {W = V}
      (P13.includeFaces {U = U} {p = p} u) lowerPair

    localPair : (p : C) → P13.TotalProgram13 (Below p) (T p)
    localPair p = P13.canonicalTotal13 (Below p) (T p) (propT p) (P13.insideImage p)

    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P13.cellInclusion {U = U} {V = V} (fst pair) {p = p} u

    fusedInclusion : (p : C) (u : Certificate U p) → Inc (T p) W
    fusedInclusion p u d t = j d (inclusion p u d t)

    target : (p : C) (u : Certificate U p) → P13.TotalProgram13 (Below p) V
    target p u = P13.mapTotal13 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (NC.Restricted.normalized {U = Below p} {V = U}
          (P13.includeFaces {U = U} {p = p} u) W
          (P13.mapTotal13 {U = U} {V = V} {W = W} j lowerPair))
    sourceIdentity i p u = IdComp.compose
      (Id.apply (makePair13 (Below p) W)
        (IP.mappingRestriction13 {U = Below p} {V = U} {W = V} {Z = W}
          (P13.includeFaces {U = U} {p = p} u) j lowerPair))
      (Id.reverse (NC.Restricted.certificate {U = Below p} {V = U}
        (P13.includeFaces {U = U} {p = p} u) W
        (P13.mapTotal13 {U = U} {V = V} {W = W} j lowerPair)))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
          (constEnv13 (Below p)) (makePair13 (Below p) (T p) (localPair p)))
    targetIdentity i p u = IdComp.compose
      (Id.apply (makePair13 (Below p) W)
        (IP.mappingComposition13 {U = Below p} {V = T p} {W = V} {Z = W}
          (inclusion p u) j (localPair p)))
      (Id.reverse (IA.ambientIdentity13 (Below p) {V = T p} {W = W}
        (fusedInclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P13.TotalProgram13 (Below p) V}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv13 (Below p))}
      (action i (Below p)) (source p u) (target p u)
      (NC.Restricted.normalized {U = Below p} {V = U}
        (P13.includeFaces {U = U} {p = p} u) W
        (P13.mapTotal13 {U = U} {V = V} {W = W} j lowerPair))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
        (constEnv13 (Below p)) (makePair13 (Below p) (T p) (localPair p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    pointLine : (i : I) → Sec W → Env14 U
    pointLine i s = env14 {U = U} (fst (action i U lowerPair) s)
      (λ p r u k → fst (Cell.mapPath i p u
        (P.cellProgram14 {U = U} {V = V} {image = fst pair} (snd pair) p r u) k) s)

    leftStart : NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)
    leftStart = strictPrecomposeNormalized (Target.const9 W {X = X})
      (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U)
      (Pres.leftPair U V pair)

    leftEnd : NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)
    leftEnd = Pres.leftPair U W (P.mapTotal14 {U = U} {V = V} {W = W} j pair)

    pointComparison : fst leftStart ≡ fst leftEnd
    pointComparison i = pointLine i

    pointIdentityLine : (i : I) → Id.Identity (pointComparison i) (fst leftEnd)
    pointIdentityLine i = Id.identity {A = Sec W → Env14 U} {x = fst leftEnd}

    leftIdentity : Id.Identity leftStart leftEnd
    leftIdentity = IdComp.pairIdentity
      {A = Sec W → Env14 U}
      {B = λ f → (x : X) → constEnv14 U x ≡ f (Target.const9 W {X = X} x)}
      {a = fst leftStart} {a' = fst leftEnd}
      (pointIdentityLine i0) (snd leftStart) (snd leftEnd)
      Id.identity

    startIdentity : Id.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U)
        (makePair14 U V pair))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U)
        (Pres.leftPair U V pair))
    startIdentity = Id.apply
      {A = NormalizedMap (Target.const9 V {X = X}) (constEnv14 U)}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)}
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U))
      (Pres.actualToLeft U V pair)

    certificate : Id.Identity
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X}) (constEnv14 U)
        (makePair14 U V pair))
      (makePair14 U W (P.mapTotal14 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.compose
      {A = NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)}
      startIdentity (IdComp.compose
        {A = NormalizedMap (Target.const9 W {X = X}) (constEnv14 U)}
        leftIdentity (Id.reverse (Pres.actualToLeft U W
          (P.mapTotal14 {U = U} {V = V} {W = W} j pair))))

    comparison :
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv14 U) (makePair14 U V pair)
      ≡ makePair14 U W (P.mapTotal14 {U = U} {V = V} {W = W} j pair)
    comparison = Right.rightPath certificate

  open Ambient14 public using () renaming (comparison to makeAmbient14)

  restrictPair14 : {U V : Region} → Include U V →
    NormalizedMap (constEnv14 V) (constEnv14 U)
  restrictPair14 {U = U} {V = V} j = restrictEnv14 {U = U} {V = V} j , (λ x → refl)
