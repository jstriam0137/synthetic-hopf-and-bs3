{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataAmbientTyped10 where

-- Complete normalized ambient comparison and restriction over the
-- independently checked stage10 core. Later laws import this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData10Constants as Environments
import Hopf.Cochains.NeutralPathExport as Paths
import Hopf.Carriers.Induction.CarrierRestrictionData9 as Programs9
import Hopf.Carriers.Induction.CarrierRestrictionDataIdentities9 as ProgramIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity9 as SourceIdentities
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity9 as AmbientIdentities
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
      Env9; constEnv9; makePair9; canonicalPair9;
      Env10; env10; constEnv10; restrictEnv10; makeEnv10; makePair10; lowerEnv10;
      makeAmbient9; makeEnv9; localEnv9; restrictEnv9; at9; Below; Certificate)
  open E public
  module P9 = Programs9.Construction C D pr le weak rank ident T propT inside
    using (TotalProgram9; mapTotal9; restrictTotal9; cellInclusion; includeFaces;
      canonicalTotal9; insideImage)

  module IP = ProgramIdentities.Construction C D pr le weak rank ident T propT inside
    using (mappingRestriction9; mappingComposition9)
  module IS = SourceIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity9)
  module IA = AmbientIdentities.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity9)

  module Ambient10 (U : Region) {V W : Ambient} (j : Inc V W)
    (pair : P.TotalProgram10 U V) where
    lowerPair : P9.TotalProgram9 U V
    lowerPair = fst pair , P.lowerProgram10 {U = U} {V = V} {image = fst pair} (snd pair)

    action : (i : I) (R : Region) → P9.TotalProgram9 R V →
      NormalizedMap (Target.const9 W {X = X}) (constEnv9 R)
    action i R program = Right.rightPath (IA.ambientIdentity9 R {V = V} {W = W} j program) i

    source : (p : C) (u : Certificate U p) → P9.TotalProgram9 (Below p) V
    source p u = P9.restrictTotal9 {U = Below p} {V = U} {W = V}
      (P9.includeFaces {U = U} {p = p} u) lowerPair

    localPair : (p : C) → P9.TotalProgram9 (Below p) (T p)
    localPair p = P9.canonicalTotal9 (Below p) (T p) (propT p) (P9.insideImage p)

    inclusion : (p : C) (u : Certificate U p) → Inc (T p) V
    inclusion p u = P9.cellInclusion {U = U} {V = V} (fst pair) {p = p} u

    fusedInclusion : (p : C) (u : Certificate U p) → Inc (T p) W
    fusedInclusion p u d t = j d (inclusion p u d t)

    target : (p : C) (u : Certificate U p) → P9.TotalProgram9 (Below p) V
    target p u = P9.mapTotal9 {U = Below p} {V = T p} {W = V}
      (inclusion p u) (localPair p)

    sourceIdentity : (i : I) (p : C) (u : Certificate U p) (s : Sec W) →
      Id.Identity (fst (action i (Below p) (source p u)) s)
        (restrictEnv9 {U = Below p} {V = U} (P9.includeFaces {U = U} {p = p} u)
          (fst (action i U lowerPair) s))
    sourceIdentity i p u s = IdComp.compose
      (Id.apply (λ program → makeEnv9 (Below p) W program s)
        (IP.mappingRestriction9 {U = Below p} {V = U} {W = V} {Z = W}
          (P9.includeFaces {U = U} {p = p} u) j lowerPair))
      (Id.reverse (Id.apply (λ f → f s)
        (IS.sourceIdentity9 {U = Below p} {V = U}
          (P9.includeFaces {U = U} {p = p} u) W
          (P9.mapTotal9 {U = U} {V = V} {W = W} j lowerPair))))

    targetIdentity : (i : I) (p : C) (u : Certificate U p) (s : Sec W) →
      Id.Identity (fst (action i (Below p) (target p u)) s)
        (localEnv9 p (Target.res9 {U = T p} {V = W}
          (fusedInclusion p u) {X = X} s))
    targetIdentity i p u s = IdComp.compose
      (Id.apply (λ program → makeEnv9 (Below p) W program s)
        (IP.mappingComposition9 {U = Below p} {V = T p} {W = V} {Z = W}
          (inclusion p u) j (localPair p)))
      (Id.reverse (Id.apply (λ normalized → fst normalized s)
        (IA.ambientIdentity9 (Below p) {V = T p} {W = W}
          (fusedInclusion p u) (localPair p))))

    module Cell (i : I) (p : C) (u : Certificate U p) (s : Sec W) = Operations.PathMap
      {A = P9.TotalProgram9 (Below p) V} {B = Env9 (Below p)}
      (λ program → fst (action i (Below p) program) s)
      (source p u) (target p u)
      (restrictEnv9 {U = Below p} {V = U} (P9.includeFaces {U = U} {p = p} u)
        (fst (action i U lowerPair) s))
      (localEnv9 p (Target.res9 {U = T p} {V = W}
        (fusedInclusion p u) {X = X} s))
      (sourceIdentity i p u s) (targetIdentity i p u s)

    comparison :
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (constEnv10 U) (makePair10 U V pair)
      ≡ makePair10 U W (P.mapTotal10 {U = U} {V = V} {W = W} j pair)
    comparison i =
      (λ s → env10 {U = U} (fst (action i U lowerPair) s)
        (λ p r u → Cell.mapPath i p u s
          (P.cellProgram10 {U = U} {V = V} {image = fst pair} (snd pair) p r u))) ,
      (λ x k → env10 {U = U} (snd (action i U lowerPair) x k)
        (λ p r u t → snd (action i (Below p)
          (P.cellProgram10 {U = U} {V = V} {image = fst pair} (snd pair) p r u t)) x k))

  open Ambient10 public using () renaming (comparison to makeAmbient10)

  restrictPair10 : {U V : Region} → Include U V →
    NormalizedMap (constEnv10 V) (constEnv10 U)
  restrictPair10 {U = U} {V = V} j = restrictEnv10 {U = U} {V = V} j , (λ x → refl)
