{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientTyped11 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage11 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData11Constants as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData10 as Programs10
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities10 as ProgramIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity10 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity10 as AmbientIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell10 as NormalizedCells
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
      Env10; constEnv10; makePair10; canonicalPair10;
      Env11; env11; constEnv11; restrictEnv11; makeEnv11; makePair11; lowerEnv11;
      makeAmbient10; makeEnv10; localEnv10; restrictEnv10; at10; Below; Certificate)
  open E public
  module P10 = Programs10.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram10; mapTotal10; restrictTotal10; cellInclusion; includeFaces;
      canonicalTotal10; insideImage)

  module IP = ProgramIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingRestriction10; mappingComposition10)
  module IS = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity10)
  module IA = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity10)

  module NC = NormalizedCells.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Restricted)

  module Ambient11 (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram11 U V) where
    lowerPair : P10.TotalProgram10 U V
    lowerPair = fst pair , P.lowerProgram11 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P10.TotalProgram10 R V →
      NormalizedMap (Target.const9 W {X = X}) (constEnv10 R)
    action i R program = Right.rightPath (IA.ambientIdentity10 R {V = V} {W = W} j program) i

    source : (p : C) (u : Certificate U p) → P10.TotalProgram10 (Below p) V
    source p u = P10.restrictTotal10 {U = Below p} {V = U} {W = V}
      (P10.includeFaces {U = U} {p = p} u) lowerPair

    localPair : (p : C) → P10.TotalProgram10 (Below p) (T p)
    localPair p = P10.canonicalTotal10 (Below p) (T p) (propT p) (P10.insideImage p)

    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P10.cellInclusion {U = U} {V = V} (fst pair) {p = p} u

    fusedInclusion : (p : C) (u : Certificate U p) → Inc (T p) W
    fusedInclusion p u d t = j d (inclusion p u d t)

    target : (p : C) (u : Certificate U p) → P10.TotalProgram10 (Below p) V
    target p u = P10.mapTotal10 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (source p u))
        (NC.Restricted.normalized {U = Below p} {V = U}
          (P10.includeFaces {U = U} {p = p} u) W
          (P10.mapTotal10 {U = U} {V = V} {W = W} j lowerPair))
    sourceIdentity i p u = IdComp.compose
      (Id.apply (makePair10 (Below p) W)
        (IP.mappingRestriction10 {U = Below p} {V = U} {W = V} {Z = W}
          (P10.includeFaces {U = U} {p = p} u) j lowerPair))
      (Id.reverse (NC.Restricted.certificate {U = Below p} {V = U}
        (P10.includeFaces {U = U} {p = p} u) W
        (P10.mapTotal10 {U = U} {V = V} {W = W} j lowerPair)))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) →
      Id.Identity (action i (Below p) (target p u))
        (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
          (constEnv10 (Below p)) (makePair10 (Below p) (T p) (localPair p)))
    targetIdentity i p u = IdComp.compose
      (Id.apply (makePair10 (Below p) W)
        (IP.mappingComposition10 {U = Below p} {V = T p} {W = V} {Z = W}
          (inclusion p u) j (localPair p)))
      (Id.reverse (IA.ambientIdentity10 (Below p) {V = T p} {W = W}
        (fusedInclusion p u) (localPair p)))

    module Cell (i : I) (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P10.TotalProgram10 (Below p) V}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv10 (Below p))}
      (action i (Below p)) (source p u) (target p u)
      (NC.Restricted.normalized {U = Below p} {V = U}
        (P10.includeFaces {U = U} {p = p} u) W
        (P10.mapTotal10 {U = U} {V = V} {W = W} j lowerPair))
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = T p} {V = W} (fusedInclusion p u) {X = X})
        (constEnv10 (Below p)) (makePair10 (Below p) (T p) (localPair p)))
      (sourceIdentity i p u) (targetIdentity i p u)

    comparison :
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv11 U) (makePair11 U V pair)
      ≡ makePair11 U W (P.mapTotal11 {U = U} {V = V} {W = W} j pair)
    comparison i =
      (λ s → env11 {U = U} (fst (action i U lowerPair) s)
        (λ p r u k → fst (Cell.mapPath i p u
          (P.cellProgram11 {U = U} {V = V} {image = fst pair} (snd pair) p r u) k) s)) ,
      (λ x k → env11 {U = U} (snd (action i U lowerPair) x k)
        (λ p r u t → snd (Cell.mapPath i p u
          (P.cellProgram11 {U = U} {V = V} {image = fst pair} (snd pair) p r u) t) x k))

  open Ambient11 public using () renaming (comparison to makeAmbient11)

  restrictPair11 : {U V : Region} → Include U V →
    NormalizedMap (constEnv11 V) (constEnv11 U)
  restrictPair11 {U = U} {V = V} j = restrictEnv11 {U = U} {V = V} j , (λ x → refl)
