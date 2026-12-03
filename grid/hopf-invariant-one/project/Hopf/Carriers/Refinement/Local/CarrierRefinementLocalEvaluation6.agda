{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Local.CarrierRefinementLocalEvaluation6 where

-- Compare the full stage-6 cell operators on the solid local path
-- domain. The ambient source environment itself need not be solid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (Package; strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Cochains.LocalExtensionDataDomain
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation6 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData6 as Refinement
import Hopf.Carriers.Refinement.Local.CarrierRefinementEvaluation5 as Previous

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T K : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (propK : (p : C) (d : D) → isProp (K p d))
  (insideT : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (insideK : (q p : C) → pr q p → (d : D) → K q d → K p d)
  (j : (p : C) (d : D) → T p d → K p d)
  (X : Type ℓ) where

  module RT = Reading.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module RK = Reading.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module E = Refinement.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)
  module S = RT.S
  module Target = RT.Target

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Small = RT.Solid solidT using (Model6; previous6; unit; readEnv5; keepEnv5; localField6; keepCell6; readEnv6; keepEnv6; readEnvPair6)
    module Large = RK.Solid solidK using (Model6; previous6; unit; readEnv5; keepEnv5; localField6; keepCell6; readEnv6; keepEnv6; readEnvPair6)
    module Phi = E.Solid solidK using (pair5; localComparison5; pair6; keep6)
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidT solidK
      using (readerComparison5)

    smallDomain : C → Type ℓ
    smallDomain p = LocalDomain (RT.E.localEnv5 p)
    largeDomain : C → Type ℓ
    largeDomain p = LocalDomain (RK.E.localEnv5 p)

    smallUnit : (p : C) → X ≃ smallDomain p
    smallUnit p = localDomainEquiv (Small.unit p) (RT.E.localEnv5 p)
    largeUnit : (p : C) → X ≃ largeDomain p
    largeUnit p = localDomainEquiv (Large.unit p) (RK.E.localEnv5 p)

    module DomainChange (p : C) = Change.Compatible
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (RK.E.localEnv5 p) (RT.E.localEnv5 p)
      (Phi.pair5 (S.Below p)) (Phi.localComparison5 p)

    smallPackage : (m : Small.Model6) (p : C) (r : rank p ≡ 5) →
      Package (equivFun (smallUnit p)) (S.const5 (S.Below p) {X = X})
    smallPackage m p r =
      ((λ z → Small.readEnv5 (Small.previous6 m) (S.Below p) (fst (snd z))) ,
        Small.keepEnv5 (Small.previous6 m) (S.Below p)) ,
      ((λ z → Small.localField6 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Small.keepCell6 m p r)

    largePackage : (m : Large.Model6) (p : C) (r : rank p ≡ 5) →
      Package (equivFun (largeUnit p)) (S.const5 (S.Below p) {X = X})
    largePackage m p r =
      ((λ z → Large.readEnv5 (Large.previous6 m) (S.Below p) (fst (snd z))) ,
        Large.keepEnv5 (Large.previous6 m) (S.Below p)) ,
      ((λ z → Large.localField6 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Large.keepCell6 m p r)

    smallComposedPackage : (m : Small.Model6) (p : C) (r : rank p ≡ 5) →
      Package (equivFun (largeUnit p)) (S.const5 (S.Below p) {X = X})
    smallComposedPackage m p r = composePackage
      (equivFun (largeUnit p)) (equivFun (smallUnit p)) (S.const5 (S.Below p) {X = X})
      (DomainChange.domainPair p) (smallPackage m p r)

    composite : Small.Model6 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv6 U) (S.const6 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv6 U) (RT.E.constEnv6 U)
      (S.const6 U {X = X}) (Phi.pair6 U) (Small.readEnvPair6 m U)

    lowerBase : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv6 U) (S.const6 U {X = X}) S.lower6 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv6 U) RK.E.lowerEnv6
        (S.const5 U {X = X}) (RK.Solid.readEnvPair5 solidK (Large.previous6 n) U)
    lowerBase m n U = adjustStart
      (λ i x → cong-∙ S.lower6 (Small.keepEnv6 m U x)
        (cong (Small.readEnv6 m U) (Phi.keep6 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv6 U) RK.E.lowerEnv6
        (S.const5 U {X = X}))
        (Prior.readerComparison5 (Small.previous6 m) (Large.previous6 n) U))


    all : S.Region
    all _ = Unit*
    forget : (U : S.Region) (p : C) → U p → all p
    forget _ _ _ = tt*

    abstract
      globalLower : (m : Small.Model6) (n : Large.Model6) →
        PathP (λ i → (x : X) → S.const5 all x ≡
          fst (lowerBase m n all i) (RK.E.constEnv6 all x))
          (λ x → cong S.lower6 (snd (composite m all) x))
          (Large.keepEnv5 (Large.previous6 n) all)
      globalLower m n i = snd (lowerBase m n all i)

    shared : (m : Small.Model6) (n : Large.Model6) (U : S.Region) (i : I)
      (x : X) → S.const5 U x ≡ fst (lowerBase m n U i) (RK.E.constEnv6 U x)
    shared m n U i x j =
      S.res5 {U = U} {V = all} (forget U) {X = X} (globalLower m n i x j)

    boundaryBase : (m : Small.Model6) (n : Large.Model6) (p : C)
      (r : rank p ≡ 5) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    boundaryBase m n p r = adjustStart
      (λ i → snd (composePackageBoundary
        (equivFun (largeUnit p)) (equivFun (smallUnit p))
        (S.const5 (S.Below p) {X = X}) (DomainChange.domainPair p) (smallPackage m p r) i))
      (cong (strictPrecomposeNormalized (equivFun (largeUnit p))
        (λ z → fst (snd z)) (S.const5 (S.Below p) {X = X}))
        (Prior.readerComparison5 (Small.previous6 m) (Large.previous6 n) (S.Below p)))

    adjustedBoundaryComparison : (m : Small.Model6) (n : Large.Model6) (p : C)
      (r : rank p ≡ 5) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    adjustedBoundaryComparison m n p r i =
      fst (boundaryBase m n p r i) , shared m n (S.Below p) i

    abstract
      adjustedLocalOperator : (m : Small.Model6) (n : Large.Model6) (p : C)
        (r : rank p ≡ 5) →
        PathP (λ i → Op.Operators (equivFun (largeUnit p))
          (S.const5 (S.Below p) {X = X})
          (adjustedBoundaryComparison m n p r i))
          (snd (smallComposedPackage m p r)) (snd (largePackage n p r))
      adjustedLocalOperator m n p r = Op.operatorPath
        (largeUnit p) (S.const5 (S.Below p) {X = X})
        (adjustedBoundaryComparison m n p r)
        (snd (smallComposedPackage m p r)) (snd (largePackage n p r))

    adjustedLocalComparison : (m : Small.Model6) (n : Large.Model6) (p : C)
      (r : rank p ≡ 5) → smallComposedPackage m p r ≡ largePackage n p r
    adjustedLocalComparison m n p r i =
      adjustedBoundaryComparison m n p r i , adjustedLocalOperator m n p r i
