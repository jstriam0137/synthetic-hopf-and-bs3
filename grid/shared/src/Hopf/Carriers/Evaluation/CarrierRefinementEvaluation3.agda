{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierRefinementEvaluation3 where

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
import Hopf.Cochains.CochainPathComposition3 as CochainComposition
import Hopf.Carriers.Evaluation.CarrierRefinementLocalEvaluation3 as LocalReading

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

    composite : Small.Model3 → (U : S.Region) →
      NormalizedMap (RK.E.constEnv3 U) (S.const3 U {X = X})
    composite m U = composeNormalized (RK.E.constEnv3 U) (RT.E.constEnv3 U)
      (S.const3 U {X = X}) (Phi.pair3 U) (Small.readEnvPair3 m U)

    lowerComparison : (m : Small.Model3) (n : Large.Model3) (U : S.Region) →
      postcomposeNormalized (RK.E.constEnv3 U) (S.const3 U {X = X}) S.lower3 (composite m U)
      ≡ strictPrecomposeNormalized (RK.E.constEnv3 U) RK.E.lowerEnv3
        (S.const2 U {X = X}) (Large.readEnvPair2 (Large.previous3 n) U)
    lowerComparison m n U = adjustStart
      (λ i x → cong-∙ S.lower3 (Small.keepEnv3 m U x)
        (cong (Small.readEnv3 m U) (Phi.keep3 U x)) i)
      (cong (strictPrecomposeNormalized (RK.E.constEnv3 U) RK.E.lowerEnv3
        (S.const2 U {X = X}))
        (Prior.readerComparison2 (Small.previous3 m) (Large.previous3 n) U))

    localInput : (U : S.Region) (e : RK.E.Env3 U) (p : C)
      (r : rank p ≡ 2) (u : RK.E.Certificate U p) → Loc.largeDomain p
    localInput U e p r u = RK.E.at3 e p (u p (ident p)) ,
      RK.E.restrictEnv2 (RK.E.P.includeFaces u) (RK.E.lowerEnv3 e) ,
      RK.E.pathEnv3 e p r u

    interpolation3 : (m : Small.Model3) (n : Large.Model3) (U : S.Region) →
      I → NormalizedMap (RK.E.constEnv3 U) (S.const3 U {X = X})
    interpolation3 m n U i =
      (λ e → S.cochain3 (fst (lowerComparison m n U i) e)
        (λ p r u → fst (snd (Loc.adjustedLocalComparison m n p r i))
          (localInput U e p r u))) ,
      (λ x k → S.cochain3 (snd (lowerComparison m n U i) x k)
        (λ p r u → snd (snd (Loc.adjustedLocalComparison m n p r i)) x k))

    startNormal3 : (m : Small.Model3) (n : Large.Model3) (U : S.Region) →
      snd (composite m U) ≡ snd (interpolation3 m n U i0)
    startNormal3 m n U i x = CochainComposition.Construction.compositionAgrees
      C pr le weak rank X U
      (Small.keepEnv3 m U x)
      (cong (Small.readEnv3 m U) (Phi.keep3 U x)) i

    readerComparison3 : (m : Small.Model3) (n : Large.Model3) (U : S.Region) →
      composite m U ≡ Large.readEnvPair3 n U
    readerComparison3 m n U = adjustStart (startNormal3 m n U)
      (λ i → interpolation3 m n U i)
