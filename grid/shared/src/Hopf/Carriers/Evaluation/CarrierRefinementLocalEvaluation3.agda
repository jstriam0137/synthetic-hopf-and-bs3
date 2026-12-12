{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierRefinementLocalEvaluation3 where

-- Compare the full stage-3 cell operators on the solid local path
-- domain. The ambient source environment itself need not be solid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (Package; strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Cochains.LocalExtensionDataDomain
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation3 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData3 as Refinement
import Hopf.Carriers.Evaluation.CarrierRefinementEvaluation2 as Previous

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
    T K propT propK insideT insideK j X
  module S = RT.S
  module Target = RT.Target

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Small = RT.Solid solidT
    module Large = RK.Solid solidK
    module Phi = E.Solid solidK
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidT solidK
      using (readerComparison2)

    smallDomain : C → Type ℓ
    smallDomain p = LocalDomain (RT.E.localEnv2 p)
    largeDomain : C → Type ℓ
    largeDomain p = LocalDomain (RK.E.localEnv2 p)

    smallUnit : (p : C) → X ≃ smallDomain p
    smallUnit p = localDomainEquiv (Small.unit p) (RT.E.localEnv2 p)
    largeUnit : (p : C) → X ≃ largeDomain p
    largeUnit p = localDomainEquiv (Large.unit p) (RK.E.localEnv2 p)

    module DomainChange (p : C) = Change.Compatible
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (RK.E.localEnv2 p) (RT.E.localEnv2 p)
      (Phi.pair2 (S.Below p)) (Phi.localComparison2 p)

    smallPackage : (m : Small.Model3) (p : C) (r : rank p ≡ 2) →
      Package (equivFun (smallUnit p)) (S.const2 (S.Below p) {X = X})
    smallPackage m p r =
      ((λ z → Small.readEnv2 (Small.previous3 m) (S.Below p) (fst (snd z))) ,
        Small.keepEnv2 (Small.previous3 m) (S.Below p)) ,
      ((λ z → Small.localField3 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Small.keepCell3 m p r)

    largePackage : (m : Large.Model3) (p : C) (r : rank p ≡ 2) →
      Package (equivFun (largeUnit p)) (S.const2 (S.Below p) {X = X})
    largePackage m p r =
      ((λ z → Large.readEnv2 (Large.previous3 m) (S.Below p) (fst (snd z))) ,
        Large.keepEnv2 (Large.previous3 m) (S.Below p)) ,
      ((λ z → Large.localField3 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Large.keepCell3 m p r)

    smallComposedPackage : (m : Small.Model3) (p : C) (r : rank p ≡ 2) →
      Package (equivFun (largeUnit p)) (S.const2 (S.Below p) {X = X})
    smallComposedPackage m p r = composePackage
      (equivFun (largeUnit p)) (equivFun (smallUnit p)) (S.const2 (S.Below p) {X = X})
      (DomainChange.domainPair p) (smallPackage m p r)

    boundaryComparison : (m : Small.Model3) (n : Large.Model3) (p : C)
      (r : rank p ≡ 2) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    boundaryComparison m n p r =
      composePackageBoundary (equivFun (largeUnit p)) (equivFun (smallUnit p))
        (S.const2 (S.Below p) {X = X}) (DomainChange.domainPair p) (smallPackage m p r)
      ∙ cong (strictPrecomposeNormalized (equivFun (largeUnit p))
          (λ z → fst (snd z)) (S.const2 (S.Below p) {X = X}))
        (Prior.readerComparison2 (Small.previous3 m) (Large.previous3 n) (S.Below p))

    localComparison : (m : Small.Model3) (n : Large.Model3) (p : C)
      (r : rank p ≡ 2) → smallComposedPackage m p r ≡ largePackage n p r
    localComparison m n p r = Compare.packageOverBoundary
      (Large.unit p) (RK.E.localEnv2 p) (S.const2 (S.Below p) {X = X})
      (smallComposedPackage m p r) (largePackage n p r) (boundaryComparison m n p r)

    adjustedBoundaryComparison : (m : Small.Model3) (n : Large.Model3) (p : C)
      (r : rank p ≡ 2) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    adjustedBoundaryComparison m n p r = adjustStart
      (λ i → snd (composePackageBoundary
        (equivFun (largeUnit p)) (equivFun (smallUnit p))
        (S.const2 (S.Below p) {X = X}) (DomainChange.domainPair p) (smallPackage m p r) i))
      (cong (strictPrecomposeNormalized (equivFun (largeUnit p))
        (λ z → fst (snd z)) (S.const2 (S.Below p) {X = X}))
        (Prior.readerComparison2 (Small.previous3 m) (Large.previous3 n) (S.Below p)))

    abstract
      adjustedLocalOperator : (m : Small.Model3) (n : Large.Model3) (p : C)
        (r : rank p ≡ 2) →
        PathP (λ i → Op.Operators (equivFun (largeUnit p))
          (S.const2 (S.Below p) {X = X})
          (adjustedBoundaryComparison m n p r i))
          (snd (smallComposedPackage m p r)) (snd (largePackage n p r))
      adjustedLocalOperator m n p r = Op.operatorPath
        (largeUnit p) (S.const2 (S.Below p) {X = X})
        (adjustedBoundaryComparison m n p r)
        (snd (smallComposedPackage m p r)) (snd (largePackage n p r))

    adjustedLocalComparison : (m : Small.Model3) (n : Large.Model3) (p : C)
      (r : rank p ≡ 2) → smallComposedPackage m p r ≡ largePackage n p r
    adjustedLocalComparison m n p r i =
      adjustedBoundaryComparison m n p r i , adjustedLocalOperator m n p r i
