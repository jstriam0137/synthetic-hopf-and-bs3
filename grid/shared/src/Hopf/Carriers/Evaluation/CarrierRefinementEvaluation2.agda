{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierRefinementEvaluation2 where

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
import Hopf.Cochains.CochainPathComposition2 as CochainComposition
import Hopf.Carriers.Evaluation.CarrierRefinementLocalEvaluation2 as LocalReading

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
    T K propT propK insideT insideK j X
  module RT = L.RT
  module RK = L.RK
  module S = L.S
  module Target = L.Target

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Loc = L.Solid solidT solidK
    module Small = Loc.Small
    module Large = Loc.Large
    module Phi = Loc.Phi
    module Prior = Loc.Prior

    composite : Small.Model2 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv2 U) (S.const2 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv2 U) (RT.E.constEnv2 U)
      (S.const2 U {X = X}) (Phi.pair2 U) (Small.readEnvPair2 m U)

    lowerComparison : (m : Small.Model2) (n : Large.Model2) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv2 U) (S.const2 U {X = X}) S.lower2 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv2 U) RK.E.lowerEnv2
        (S.const1 U {X = X}) (Large.readEnvPair1 (Large.previous2 n) U)
    lowerComparison m n U = adjustStart
      (λ i x → cong-∙ S.lower2 (Small.keepEnv2 m U x)
        (cong (Small.readEnv2 m U) (Phi.keep2 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv2 U) RK.E.lowerEnv2
        (S.const1 U {X = X}))
        (Prior.compare1 (Small.previous2 m) (Large.previous2 n) U))

    localInput : (U : S.Region) (e : RK.E.Env2 U) (p : C)
      (r : rank p ≡ 1) (u : RK.E.Certificate U p) → Loc.largeDomain p
    localInput U e p r u = RK.E.at2 e p (u p (ident p)) ,
      RK.E.restrictEnv1 (RK.E.P.includeFaces u) (RK.E.lowerEnv2 e) ,
      RK.E.pathEnv2 e p r u

    interpolation2 : (m : Small.Model2) (n : Large.Model2) (U : S.Region) →
      I → NormalizedMap (RK.E.constEnv2 U) (S.const2 U {X = X})
    interpolation2 m n U i =
      (λ e → S.cochain2 (fst (lowerComparison m n U i) e)
        (λ p r u → fst (snd (Loc.adjustedLocalComparison m n p r i))
          (localInput U e p r u))) ,
      (λ x k → S.cochain2 (snd (lowerComparison m n U i) x k)
        (λ p r u → snd (snd (Loc.adjustedLocalComparison m n p r i)) x k))

    startNormal2 : (m : Small.Model2) (n : Large.Model2) (U : S.Region) →
      snd (composite m U) ≡ snd (interpolation2 m n U i0)
    startNormal2 m n U i x = CochainComposition.Construction.compositionAgrees
      C pr le weak rank X U
      (Small.keepEnv2 m U x)
      (cong (Small.readEnv2 m U) (Phi.keep2 U x)) i

    readerComparison2 : (m : Small.Model2) (n : Large.Model2) (U : S.Region) →
      composite m U ≡ Large.readEnvPair2 n U
    readerComparison2 m n U = adjustStart (startNormal2 m n U)
      (λ i → interpolation2 m n U i)
