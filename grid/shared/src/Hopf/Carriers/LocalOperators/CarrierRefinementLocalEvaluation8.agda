{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.LocalOperators.CarrierRefinementLocalEvaluation8 where

-- Compare the full stage-8 cell operators on the solid local path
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation8 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData8 as Refinement
import Hopf.Carriers.LocalOperators.CarrierRefinementEvaluation7 as Previous
import Hopf.Carriers.Boundary.Frames.CochainPathComposition8 as CochainComposition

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
    module Small = RT.Solid solidT using (Model8; previous8; unit; readEnv7; keepEnv7; localField8; keepCell8; readEnv8; keepEnv8; readEnvPair8)
    module Large = RK.Solid solidK using (Model8; previous8; unit; readEnv7; keepEnv7; localField8; keepCell8; readEnv8; keepEnv8; readEnvPair8)
    module Phi = E.Solid solidK using (pair7; localComparison7; pair8; keep8)
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidT solidK
      using (readerComparison7)

    smallDomain : C → Type ℓ
    smallDomain p = LocalDomain (RT.E.localEnv7 p)
    largeDomain : C → Type ℓ
    largeDomain p = LocalDomain (RK.E.localEnv7 p)

    smallUnit : (p : C) → X ≃ smallDomain p
    smallUnit p = localDomainEquiv (Small.unit p) (RT.E.localEnv7 p)
    largeUnit : (p : C) → X ≃ largeDomain p
    largeUnit p = localDomainEquiv (Large.unit p) (RK.E.localEnv7 p)

    module DomainChange (p : C) = Change.Compatible
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (RK.E.localEnv7 p) (RT.E.localEnv7 p)
      (Phi.pair7 (S.Below p)) (Phi.localComparison7 p)

    smallPackage : (m : Small.Model8) (p : C) (r : rank p ≡ 7) →
      Package (equivFun (smallUnit p)) (S.const7 (S.Below p) {X = X})
    smallPackage m p r =
      ((λ z → Small.readEnv7 (Small.previous8 m) (S.Below p) (fst (snd z))) ,
        Small.keepEnv7 (Small.previous8 m) (S.Below p)) ,
      ((λ z → Small.localField8 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Small.keepCell8 m p r)

    largePackage : (m : Large.Model8) (p : C) (r : rank p ≡ 7) →
      Package (equivFun (largeUnit p)) (S.const7 (S.Below p) {X = X})
    largePackage m p r =
      ((λ z → Large.readEnv7 (Large.previous8 m) (S.Below p) (fst (snd z))) ,
        Large.keepEnv7 (Large.previous8 m) (S.Below p)) ,
      ((λ z → Large.localField8 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Large.keepCell8 m p r)

    all : S.Region
    all _ = Unit*
    forget : (U : S.Region) (p : C) → U p → all p
    forget _ _ _ = tt*

    composite : Small.Model8 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv8 U) (S.const8 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv8 U) (RT.E.constEnv8 U)
      (S.const8 U {X = X}) (Phi.pair8 U) (Small.readEnvPair8 m U)

    private
      module F = CochainComposition.Construction C pr le weak rank X all
      composedNormal : (m : Small.Model8) (x : X) →
        S.const8 all x ≡ fst (composite m all) (RK.E.constEnv8 all x)
      composedNormal m x = F.pointwiseComposite (Small.keepEnv8 m all x)
        (cong (Small.readEnv8 m all) (Phi.keep8 all x))

    smallComposedPackage : (m : Small.Model8) (p : C) (r : rank p ≡ 7) →
      Package (equivFun (largeUnit p)) (S.const7 (S.Below p) {X = X})
    smallComposedPackage m p r =
      ((λ z → fst (fst (smallPackage m p r)) (DomainChange.domainMap p z)) ,
        (λ x k → S.res7 {U = S.Below p} {V = all} (forget (S.Below p)) {X = X}
          (S.lower8 (composedNormal m x k)))) ,
      ((λ z → fst (snd (smallPackage m p r)) (DomainChange.domainMap p z)) ,
        (λ x k → F.S.layer8 (composedNormal m x k) p r (λ _ _ → tt*)))

    lowerBase : (m : Small.Model8) (n : Large.Model8) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv8 U) (S.const8 U {X = X}) S.lower8 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv8 U) RK.E.lowerEnv8
        (S.const7 U {X = X}) (RK.Solid.readEnvPair7 solidK (Large.previous8 n) U)
    lowerBase m n U = adjustStart
      (λ i x → cong-∙ S.lower8 (Small.keepEnv8 m U x)
        (cong (Small.readEnv8 m U) (Phi.keep8 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv8 U) RK.E.lowerEnv8
        (S.const7 U {X = X}))
        (Prior.readerComparison7 (Small.previous8 m) (Large.previous8 n) U))


    abstract
      globalLower : (m : Small.Model8) (n : Large.Model8) →
        PathP (λ i → (x : X) → S.const7 all x ≡
          fst (lowerBase m n all i) (RK.E.constEnv8 all x))
          (λ x → cong S.lower8 (snd (composite m all) x))
          (Large.keepEnv7 (Large.previous8 n) all)
      globalLower m n i = snd (lowerBase m n all i)

    shared : (m : Small.Model8) (n : Large.Model8) (U : S.Region) (i : I)
      (x : X) → S.const7 U x ≡ fst (lowerBase m n U i) (RK.E.constEnv8 U x)
    shared m n U i x j =
      S.res7 {U = U} {V = all} (forget U) {X = X} (globalLower m n i x j)

    adjustedBoundaryComparison : (m : Small.Model8) (n : Large.Model8) (p : C)
      (r : rank p ≡ 7) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    adjustedBoundaryComparison m n p r i =
      (λ z → fst (Prior.readerComparison7 (Small.previous8 m) (Large.previous8 n)
        (S.Below p) i) (fst (snd z))) , shared m n (S.Below p) i

    abstract
      adjustedLocalOperator : (m : Small.Model8) (n : Large.Model8) (p : C)
        (r : rank p ≡ 7) →
        PathP (λ i → Op.Operators (equivFun (largeUnit p))
          (S.const7 (S.Below p) {X = X})
          (adjustedBoundaryComparison m n p r i))
          (snd (smallComposedPackage m p r)) (snd (largePackage n p r))
      adjustedLocalOperator m n p r = Op.operatorPath
        (largeUnit p) (S.const7 (S.Below p) {X = X})
        (adjustedBoundaryComparison m n p r)
        (snd (smallComposedPackage m p r)) (snd (largePackage n p r))

    adjustedLocalComparison : (m : Small.Model8) (n : Large.Model8) (p : C)
      (r : rank p ≡ 7) → smallComposedPackage m p r ≡ largePackage n p r
    adjustedLocalComparison m n p r i =
      adjustedBoundaryComparison m n p r i , adjustedLocalOperator m n p r i
