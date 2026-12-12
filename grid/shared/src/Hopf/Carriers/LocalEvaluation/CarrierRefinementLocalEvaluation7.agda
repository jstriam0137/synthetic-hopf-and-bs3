{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.LocalEvaluation.CarrierRefinementLocalEvaluation7 where

-- Compare the full stage-7 cell operators on the solid local path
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation7 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData7 as Refinement
import Hopf.Carriers.Refinement.Local.CarrierRefinementEvaluation6 as Previous
import Hopf.Carriers.Refinement.Local.CochainPathComposition7 as CochainComposition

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
    module Small = RT.Solid solidT using (Model7; previous7; unit; readEnv6; keepEnv6; localField7; keepCell7; readEnv7; keepEnv7; readEnvPair7)
    module Large = RK.Solid solidK using (Model7; previous7; unit; readEnv6; keepEnv6; localField7; keepCell7; readEnv7; keepEnv7; readEnvPair7)
    module Phi = E.Solid solidK using (pair6; localComparison6; pair7; keep7)
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidT solidK
      using (readerComparison6)

    smallDomain : C → Type ℓ
    smallDomain p = LocalDomain (RT.E.localEnv6 p)
    largeDomain : C → Type ℓ
    largeDomain p = LocalDomain (RK.E.localEnv6 p)

    smallUnit : (p : C) → X ≃ smallDomain p
    smallUnit p = localDomainEquiv (Small.unit p) (RT.E.localEnv6 p)
    largeUnit : (p : C) → X ≃ largeDomain p
    largeUnit p = localDomainEquiv (Large.unit p) (RK.E.localEnv6 p)

    module DomainChange (p : C) = Change.Compatible
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (RK.E.localEnv6 p) (RT.E.localEnv6 p)
      (Phi.pair6 (S.Below p)) (Phi.localComparison6 p)

    smallPackage : (m : Small.Model7) (p : C) (r : rank p ≡ 6) →
      Package (equivFun (smallUnit p)) (S.const6 (S.Below p) {X = X})
    smallPackage m p r =
      ((λ z → Small.readEnv6 (Small.previous7 m) (S.Below p) (fst (snd z))) ,
        Small.keepEnv6 (Small.previous7 m) (S.Below p)) ,
      ((λ z → Small.localField7 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Small.keepCell7 m p r)

    largePackage : (m : Large.Model7) (p : C) (r : rank p ≡ 6) →
      Package (equivFun (largeUnit p)) (S.const6 (S.Below p) {X = X})
    largePackage m p r =
      ((λ z → Large.readEnv6 (Large.previous7 m) (S.Below p) (fst (snd z))) ,
        Large.keepEnv6 (Large.previous7 m) (S.Below p)) ,
      ((λ z → Large.localField7 m p r (fst (snd z)) (fst z) (snd (snd z))) ,
        Large.keepCell7 m p r)

    all : S.Region
    all _ = Unit*
    forget : (U : S.Region) (p : C) → U p → all p
    forget _ _ _ = tt*

    composite : Small.Model7 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv7 U) (S.const7 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv7 U) (RT.E.constEnv7 U)
      (S.const7 U {X = X}) (Phi.pair7 U) (Small.readEnvPair7 m U)

    private
      module F = CochainComposition.Construction C pr le weak rank X all
      composedNormal : (m : Small.Model7) (x : X) →
        S.const7 all x ≡ fst (composite m all) (RK.E.constEnv7 all x)
      composedNormal m x = F.pointwiseComposite (Small.keepEnv7 m all x)
        (cong (Small.readEnv7 m all) (Phi.keep7 all x))

    smallComposedPackage : (m : Small.Model7) (p : C) (r : rank p ≡ 6) →
      Package (equivFun (largeUnit p)) (S.const6 (S.Below p) {X = X})
    smallComposedPackage m p r =
      ((λ z → fst (fst (smallPackage m p r)) (DomainChange.domainMap p z)) ,
        (λ x k → S.res6 {U = S.Below p} {V = all} (forget (S.Below p)) {X = X}
          (S.lower7 (composedNormal m x k)))) ,
      ((λ z → fst (snd (smallPackage m p r)) (DomainChange.domainMap p z)) ,
        (λ x k → F.S.layer7 (composedNormal m x k) p r (λ _ _ → tt*)))

    lowerBase : (m : Small.Model7) (n : Large.Model7) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv7 U) (S.const7 U {X = X}) S.lower7 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv7 U) RK.E.lowerEnv7
        (S.const6 U {X = X}) (RK.Solid.readEnvPair6 solidK (Large.previous7 n) U)
    lowerBase m n U = adjustStart
      (λ i x → cong-∙ S.lower7 (Small.keepEnv7 m U x)
        (cong (Small.readEnv7 m U) (Phi.keep7 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv7 U) RK.E.lowerEnv7
        (S.const6 U {X = X}))
        (Prior.readerComparison6 (Small.previous7 m) (Large.previous7 n) U))


    abstract
      globalLower : (m : Small.Model7) (n : Large.Model7) →
        PathP (λ i → (x : X) → S.const6 all x ≡
          fst (lowerBase m n all i) (RK.E.constEnv7 all x))
          (λ x → cong S.lower7 (snd (composite m all) x))
          (Large.keepEnv6 (Large.previous7 n) all)
      globalLower m n i = snd (lowerBase m n all i)

    shared : (m : Small.Model7) (n : Large.Model7) (U : S.Region) (i : I)
      (x : X) → S.const6 U x ≡ fst (lowerBase m n U i) (RK.E.constEnv7 U x)
    shared m n U i x j =
      S.res6 {U = U} {V = all} (forget U) {X = X} (globalLower m n i x j)

    adjustedBoundaryComparison : (m : Small.Model7) (n : Large.Model7) (p : C)
      (r : rank p ≡ 6) →
      fst (smallComposedPackage m p r) ≡ fst (largePackage n p r)
    adjustedBoundaryComparison m n p r i =
      (λ z → fst (Prior.readerComparison6 (Small.previous7 m) (Large.previous7 n)
        (S.Below p) i) (fst (snd z))) , shared m n (S.Below p) i

    abstract
      adjustedLocalOperator : (m : Small.Model7) (n : Large.Model7) (p : C)
        (r : rank p ≡ 6) →
        PathP (λ i → Op.Operators (equivFun (largeUnit p))
          (S.const6 (S.Below p) {X = X})
          (adjustedBoundaryComparison m n p r i))
          (snd (smallComposedPackage m p r)) (snd (largePackage n p r))
      adjustedLocalOperator m n p r = Op.operatorPath
        (largeUnit p) (S.const6 (S.Below p) {X = X})
        (adjustedBoundaryComparison m n p r)
        (snd (smallComposedPackage m p r)) (snd (largePackage n p r))

    adjustedLocalComparison : (m : Small.Model7) (n : Large.Model7) (p : C)
      (r : rank p ≡ 6) → smallComposedPackage m p r ≡ largePackage n p r
    adjustedLocalComparison m n p r i =
      adjustedBoundaryComparison m n p r i , adjustedLocalOperator m n p r i
