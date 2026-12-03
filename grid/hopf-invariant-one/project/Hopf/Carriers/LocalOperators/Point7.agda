{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.LocalOperators.Point7 where

-- Assemble normalized local cell comparisons over their prescribed
-- lower-reader path. No solidity is required of the source region.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Carriers.Refinement.Local.CochainPathComposition7 as CochainComposition
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedIdentityPackagePrecomposition as PackagePre
open import Hopf.Carriers.Base.CarrierNaturality using (Package)
import Hopf.Carriers.LocalEvaluation.CarrierRefinementLocalEvaluation7 as LocalReading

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
      using (module Small; module Large; module Phi; module Prior; largeDomain; largeUnit; adjustedLocalOperator; adjustedLocalComparison; lowerBase; shared)
    module Small = Loc.Small
    module Large = Loc.Large
    module Phi = Loc.Phi
    module Prior = Loc.Prior

    composite : Small.Model7 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv7 U) (S.const7 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv7 U) (RT.E.constEnv7 U)
      (S.const7 U {X = X}) (Phi.pair7 U) (Small.readEnvPair7 m U)

    lowerComparison : (m : Small.Model7) (n : Large.Model7) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv7 U) (S.const7 U {X = X}) S.lower7 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv7 U) RK.E.lowerEnv7
        (S.const6 U {X = X}) (L.RK.Solid.readEnvPair6 solidK (Large.previous7 n) U)
    lowerComparison m n U i = fst (Loc.lowerBase m n U i) , Loc.shared m n U i

    localInput : (U : S.Region) (e : RK.E.Env7 U) (p : C)
      (r : rank p ≡ 6) (u : RK.E.Certificate U p) → Loc.largeDomain p
    localInput U e p r u = RK.E.at7 e p (u p (ident p)) ,
      RK.E.restrictEnv6 (RK.E.P.includeFaces u) (RK.E.lowerEnv7 e) ,
      RK.E.pathEnv7 e p r u


    point : (m : Small.Model7) (n : Large.Model7) (U : S.Region) (i : I) →
      RK.E.Env7 U → S.Cochain7 U X
    point m n U i e = S.cochain7 (fst (lowerComparison m n U i) e)
      (λ p r u → fst (Loc.adjustedLocalOperator m n p r i) (localInput U e p r u))
