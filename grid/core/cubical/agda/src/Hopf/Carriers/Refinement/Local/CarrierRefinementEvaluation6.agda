{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Local.CarrierRefinementEvaluation6 where

-- Assemble normalized local cell comparisons over their prescribed
-- lower-reader path. No solidity is required of the source region.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized; restrictComposite)
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Cochains.CochainPathComposition6 as CochainComposition
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedIdentityPackagePrecomposition as PackagePre
open import Hopf.Carriers.Base.CarrierNaturality using (Package)
import Hopf.Carriers.Refinement.Local.CarrierRefinementLocalEvaluation6 as LocalReading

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
      using (module Small; module Large; module Phi; module Prior; largeDomain; largeUnit; adjustedLocalComparison; adjustedLocalOperator; lowerBase; shared; all; forget)
    module Small = Loc.Small
    module Large = Loc.Large
    module Phi = Loc.Phi
    module Prior = Loc.Prior

    composite : Small.Model6 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv6 U) (S.const6 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv6 U) (RT.E.constEnv6 U)
      (S.const6 U {X = X}) (Phi.pair6 U) (Small.readEnvPair6 m U)

    lowerComparison : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv6 U) (S.const6 U {X = X}) S.lower6 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv6 U) RK.E.lowerEnv6
        (S.const5 U {X = X}) (L.RK.Solid.readEnvPair5 solidK (Large.previous6 n) U)
    lowerComparison m n U i = fst (Loc.lowerBase m n U i) , Loc.shared m n U i

    localInput : (U : S.Region) (e : RK.E.Env6 U) (p : C)
      (r : rank p ≡ 5) (u : RK.E.Certificate U p) → Loc.largeDomain p
    localInput U e p r u = RK.E.at6 e p (u p (ident p)) ,
      RK.E.restrictEnv5 (RK.E.P.includeFaces u) (RK.E.lowerEnv6 e) ,
      RK.E.pathEnv6 e p r u

    localInputIdentity : (U : S.Region) (p : C) (r : rank p ≡ 5)
      (u : RK.E.Certificate U p) → Id.Identity
        (λ x → localInput U (RK.E.constEnv6 U x) p r u)
        (equivFun (Loc.largeUnit p))
    localInputIdentity U p r u = Id.identity

    localPackage : (m : Small.Model6) (n : Large.Model6) (U : S.Region)
      (p : C) (r : rank p ≡ 5) (u : RK.E.Certificate U p) (i : I) →
      Package (RK.E.constEnv6 U) (S.const5 (S.Below p) {X = X})
    localPackage m n U p r u i = PackagePre.Construction.result
      (RK.E.constEnv6 U) (equivFun (Loc.largeUnit p)) (S.const5 (S.Below p) {X = X})
      (λ e → localInput U e p r u) (localInputIdentity U p r u)
      (Loc.adjustedLocalComparison m n p r i)

    point : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      I → RK.E.Env6 U → S.Cochain6 U X
    point m n U i e = S.cochain6 (fst (lowerComparison m n U i) e)
      (λ p r u → fst (snd (localPackage m n U p r u i)) e)

    abstract
      normalAll : (m : Small.Model6) (n : Large.Model6) →
        PathP (λ i → (x : X) → S.const6 Loc.all x ≡ point m n Loc.all i (RK.E.constEnv6 Loc.all x))
          (λ x → CochainComposition.Construction.pointwiseComposite C pr le weak rank X Loc.all
            (Small.keepEnv6 m Loc.all x) (cong (Small.readEnv6 m Loc.all) (Phi.keep6 Loc.all x)))
          (Large.keepEnv6 n Loc.all)
      normalAll m n i x k = S.cochain6 (Loc.shared m n Loc.all i x k)
        (λ p r u → snd (Loc.adjustedLocalOperator m n p r i) x k)

    interpolation6 : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      I → NormalizedMap (RK.E.constEnv6 U) (S.const6 U {X = X})
    interpolation6 m n U i = point m n U i ,
      (λ x j → S.res6 {U = U} {V = Loc.all} (Loc.forget U) {X = X} (normalAll m n i x j))

    startNormal6 : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      snd (composite m U) ≡ snd (interpolation6 m n U i0)
    startNormal6 m n U i x = restrictComposite
      (S.res6 {U = U} {V = Loc.all} (Loc.forget U) {X = X})
      (Small.keepEnv6 m Loc.all x)
      (cong (Small.readEnv6 m Loc.all) (Phi.keep6 Loc.all x))
      (CochainComposition.Construction.compositionAgrees C pr le weak rank X Loc.all
        (Small.keepEnv6 m Loc.all x) (cong (Small.readEnv6 m Loc.all) (Phi.keep6 Loc.all x))) i

    readerComparison6 : (m : Small.Model6) (n : Large.Model6) (U : S.Region) →
      composite m U ≡ Large.readEnvPair6 n U
    readerComparison6 m n U = adjustStart (startNormal6 m n U)
      (λ i → interpolation6 m n U i)
