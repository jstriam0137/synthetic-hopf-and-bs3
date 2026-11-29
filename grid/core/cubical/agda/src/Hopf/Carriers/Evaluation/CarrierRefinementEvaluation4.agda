{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierRefinementEvaluation4 where

-- Assemble normalized local cell comparisons over their prescribed
-- lower-reader path. No solidity is required of the source region.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Cochains.CochainPathComposition4 as CochainComposition
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedIdentityPackagePrecomposition as PackagePre
open import Hopf.Carriers.Base.CarrierNaturality using (Package)
import Hopf.Carriers.Evaluation.CarrierRefinementLocalEvaluation4 as LocalReading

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

  module L = LocalReading.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module RT; module RK; module S; module Target; module Solid)
  module RT = L.RT
  module RK = L.RK
  module S = L.S
  module Target = L.Target

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Loc = L.Solid solidT solidK
      using (module Small; module Large; module Phi; module Prior; largeDomain; largeUnit; adjustedLocalComparison)
    module Small = Loc.Small
    module Large = Loc.Large
    module Phi = Loc.Phi
    module Prior = Loc.Prior

    composite : Small.Model4 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv4 U) (S.const4 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv4 U) (RT.E.constEnv4 U)
      (S.const4 U {X = X}) (Phi.pair4 U) (Small.readEnvPair4 m U)

    lowerComparison : (m : Small.Model4) (n : Large.Model4) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv4 U) (S.const4 U {X = X}) S.lower4 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv4 U) RK.E.lowerEnv4
        (S.const3 U {X = X}) (L.RK.Solid.readEnvPair3 solidK (Large.previous4 n) U)
    lowerComparison m n U = adjustStart
      (λ i x → cong-∙ S.lower4 (Small.keepEnv4 m U x)
        (cong (Small.readEnv4 m U) (Phi.keep4 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv4 U) RK.E.lowerEnv4
        (S.const3 U {X = X}))
        (Prior.readerComparison3 (Small.previous4 m) (Large.previous4 n) U))

    localInput : (U : S.Region) (e : RK.E.Env4 U) (p : C)
      (r : rank p ≡ 3) (u : RK.E.Certificate U p) → Loc.largeDomain p
    localInput U e p r u = RK.E.at4 e p (u p (ident p)) ,
      RK.E.restrictEnv3 (RK.E.P.includeFaces u) (RK.E.lowerEnv4 e) ,
      RK.E.pathEnv4 e p r u

    localInputIdentity : (U : S.Region) (p : C) (r : rank p ≡ 3)
      (u : RK.E.Certificate U p) → Id.Identity
        (λ x → localInput U (RK.E.constEnv4 U x) p r u)
        (equivFun (Loc.largeUnit p))
    localInputIdentity U p r u = Id.identity

    localPackage : (m : Small.Model4) (n : Large.Model4) (U : S.Region)
      (p : C) (r : rank p ≡ 3) (u : RK.E.Certificate U p) (i : I) →
      Package (RK.E.constEnv4 U) (S.const3 (S.Below p) {X = X})
    localPackage m n U p r u i = PackagePre.Construction.result
      (RK.E.constEnv4 U) (equivFun (Loc.largeUnit p)) (S.const3 (S.Below p) {X = X})
      (λ e → localInput U e p r u) (localInputIdentity U p r u)
      (Loc.adjustedLocalComparison m n p r i)

    interpolation4 : (m : Small.Model4) (n : Large.Model4) (U : S.Region) →
      I → NormalizedMap (RK.E.constEnv4 U) (S.const4 U {X = X})
    interpolation4 m n U i =
      (λ e → S.cochain4 (fst (lowerComparison m n U i) e)
        (λ p r u → fst (snd (localPackage m n U p r u i)) e)) ,
      (λ x k → S.cochain4 (snd (lowerComparison m n U i) x k)
        (λ p r u → snd (snd (localPackage m n U p r u i)) x k))

    startNormal4 : (m : Small.Model4) (n : Large.Model4) (U : S.Region) →
      snd (composite m U) ≡ snd (interpolation4 m n U i0)
    startNormal4 m n U i x = CochainComposition.Construction.compositionAgrees
      C pr le weak rank X U
      (Small.keepEnv4 m U x)
      (cong (Small.readEnv4 m U) (Phi.keep4 U x)) i

    readerComparison4 : (m : Small.Model4) (n : Large.Model4) (U : S.Region) →
      composite m U ≡ Large.readEnvPair4 n U
    readerComparison4 m n U = adjustStart (startNormal4 m n U)
      (λ i → interpolation4 m n U i)
