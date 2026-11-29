{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Local.CarrierRefinementLocalEvaluation5 where

-- Compare the full stage-5 cell operators on the solid local path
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation5 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData5 as Refinement
import Hopf.Carriers.Refinement.Local.CarrierRefinementEvaluation4 as Previous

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
    module Small = RT.Solid solidT using (Model5; previous5; unit; readEnv4; keepEnv4; localField5; keepCell5; readEnv5; keepEnv5; readEnvPair5)
    module Large = RK.Solid solidK using (Model5; previous5; unit; readEnv4; keepEnv4; localField5; keepCell5; readEnv5; keepEnv5; readEnvPair5)
    module Phi = E.Solid solidK using (pair4; localComparison4; pair5; keep5)
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidT solidK
      using (readerComparison4)

    smallDomain : C → Type ℓ
    smallDomain p = LocalDomain (RT.E.localEnv4 p)
    largeDomain : C → Type ℓ
    largeDomain p = LocalDomain (RK.E.localEnv4 p)

    smallUnit : (p : C) → X ≃ smallDomain p
    smallUnit p = localDomainEquiv (Small.unit p) (RT.E.localEnv4 p)
    largeUnit : (p : C) → X ≃ largeDomain p
    largeUnit p = localDomainEquiv (Large.unit p) (RK.E.localEnv4 p)

    module DomainChange (p : C) = Change.Compatible
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (RK.E.localEnv4 p) (RT.E.localEnv4 p)
      (Phi.pair4 (S.Below p)) (Phi.localComparison4 p)

    smallPackage : (m : Small.Model5) (p : C) (r : rank p ≡ 4) →
      Package (equivFun (smallUnit p)) (S.const4 (S.Below p) {X = X})
    smallPackage m p r =
      ((λ z → Small.readEnv4 (Small.previous5 m) (S.Below p) (fst (snd z))) ,
        Small.keepEnv4 (Small.previous5 m) (S.Below p)) ,
      ((λ z → Small.localField5 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Small.keepCell5 m p r)

    largePackage : (m : Large.Model5) (p : C) (r : rank p ≡ 4) →
      Package (equivFun (largeUnit p)) (S.const4 (S.Below p) {X = X})
    largePackage m p r =
      ((λ z → Large.readEnv4 (Large.previous5 m) (S.Below p) (fst (snd z))) ,
        Large.keepEnv4 (Large.previous5 m) (S.Below p)) ,
      ((λ z → Large.localField5 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Large.keepCell5 m p r)

    smallComposedPackage : (m : Small.Model5) (p : C) (r : rank p ≡ 4) →
      Package (equivFun (largeUnit p)) (S.const4 (S.Below p) {X = X})
    smallComposedPackage m p r = composePackage
      (equivFun (largeUnit p)) (equivFun (smallUnit p)) (S.const4 (S.Below p) {X = X})
      (DomainChange.domainPair p) (smallPackage m p r)

    composite : Small.Model5 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv5 U) (S.const5 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv5 U) (RT.E.constEnv5 U)
      (S.const5 U {X = X}) (Phi.pair5 U) (Small.readEnvPair5 m U)

    lowerBase : (m : Small.Model5) (n : Large.Model5) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv5 U) (S.const5 U {X = X}) S.lower5 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv5 U) RK.E.lowerEnv5
        (S.const4 U {X = X}) (RK.Solid.readEnvPair4 solidK (Large.previous5 n) U)
    lowerBase m n U = adjustStart
      (λ i x → cong-∙ S.lower5 (Small.keepEnv5 m U x)
        (cong (Small.readEnv5 m U) (Phi.keep5 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv5 U) RK.E.lowerEnv5
        (S.const4 U {X = X}))
        (Prior.readerComparison4 (Small.previous5 m) (Large.previous5 n) U))


    all : S.Region
    all _ = Unit*
    forget : (U : S.Region) (p : C) → U p → all p
    forget _ _ _ = tt*

    abstract
      globalLower : (m : Small.Model5) (n : Large.Model5) →
        PathP (λ i → (x : X) → S.const4 all x ≡
          fst (lowerBase m n all i) (RK.E.constEnv5 all x))
          (λ x → cong S.lower5 (snd (composite m all) x))
          (Large.keepEnv4 (Large.previous5 n) all)
      globalLower m n i = snd (lowerBase m n all i)

    shared : (m : Small.Model5) (n : Large.Model5) (U : S.Region) (i : I)
      (x : X) → S.const4 U x ≡ fst (lowerBase m n U i) (RK.E.constEnv5 U x)
    shared m n U i x j =
      S.res4 {U = U} {V = all} (forget U) {X = X} (globalLower m n i x j)

    boundaryBase : (m : Small.Model5) (n : Large.Model5) (p : C)
      (r : rank p ≡ 4) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    boundaryBase m n p r = adjustStart
      (λ i → snd (composePackageBoundary
        (equivFun (largeUnit p)) (equivFun (smallUnit p))
        (S.const4 (S.Below p) {X = X}) (DomainChange.domainPair p) (smallPackage m p r) i))
      (cong (strictPrecomposeNormalized (equivFun (largeUnit p))
        (λ z → fst (snd z)) (S.const4 (S.Below p) {X = X}))
        (Prior.readerComparison4 (Small.previous5 m) (Large.previous5 n) (S.Below p)))

    adjustedBoundaryComparison : (m : Small.Model5) (n : Large.Model5) (p : C)
      (r : rank p ≡ 4) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    adjustedBoundaryComparison m n p r i =
      fst (boundaryBase m n p r i) , shared m n (S.Below p) i

    abstract
      adjustedLocalOperator : (m : Small.Model5) (n : Large.Model5) (p : C)
        (r : rank p ≡ 4) →
        PathP (λ i → Op.Operators (equivFun (largeUnit p))
          (S.const4 (S.Below p) {X = X})
          (adjustedBoundaryComparison m n p r i))
          (snd (smallComposedPackage m p r)) (snd (largePackage n p r))
      adjustedLocalOperator m n p r = Op.operatorPath
        (largeUnit p) (S.const4 (S.Below p) {X = X})
        (adjustedBoundaryComparison m n p r)
        (snd (smallComposedPackage m p r)) (snd (largePackage n p r))

    adjustedLocalComparison : (m : Small.Model5) (n : Large.Model5) (p : C)
      (r : rank p ≡ 4) → smallComposedPackage m p r ≡ largePackage n p r
    adjustedLocalComparison m n p r i =
      adjustedBoundaryComparison m n p r i , adjustedLocalOperator m n p r i
