{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData2 where

-- Change the carrier assignment while retaining the full environment
-- normalization. Only the larger carriers must be solid. Environments
-- contain actual paths and are never asserted to be propositions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
import Hopf.Carriers.Induction.CarrierExtensionData1 as FirstEnvironments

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

  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim
    T propT insideT X
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim
    K propK insideK X
  module SmallFirst = FirstEnvironments.Construction C D pr le weak rank ident tf tl tw dim
    T propT insideT X
  module Target = Small.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where

    refine1 : (U : Small.Region) → Large.Env1 U → Small.Env1 U
    refine1 U e = SmallFirst.env1 (λ p u → Target.res9 (j p) {X = X} (Large.at1 e p u))

    keep1 : (U : Small.Region) (x : X) →
      Small.constEnv1 U x ≡ refine1 U (Large.constEnv1 U x)
    keep1 U x = refl

    pair1 : (U : Small.Region) →
      NormalizedMap (Large.constEnv1 U) (Small.constEnv1 U)
    pair1 U = refine1 U , keep1 U

    source1 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env1 V) →
      Small.restrictEnv1 i (refine1 V e) ≡ refine1 U (Large.restrictEnv1 i e)
    source1 i e = refl

    localBefore1 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv1 (Small.Below p))
    localBefore1 p = (λ s → refine1 (Small.Below p) (Large.localEnv1 p s)) ,
      keep1 (Small.Below p)

    localAfter1 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv1 (Small.Below p))
    localAfter1 p = (λ s → Small.localEnv1 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison1 : (p : C) → localBefore1 p ≡ localAfter1 p
      localComparison1 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv1 (Small.Below p)) (localBefore1 p) (localAfter1 p)

    localPath1 : (p : C) (s : Large.Sec (K p)) →
      refine1 (Small.Below p) (Large.localEnv1 p s)
      ≡ Small.localEnv1 p (Target.res9 (j p) {X = X} s)
    localPath1 p s = cong (λ pair → fst pair s) (localComparison1 p)

    refine2 : (U : Small.Region) → Large.Env2 U → Small.Env2 U
    refine2 U e = Small.env2 (refine1 U (Large.lowerEnv2 e))
      (λ p r u → cong (refine1 (Small.Below p)) (Large.pathEnv2 e p r u)
        ∙ localPath1 p (Large.at2 e p (u p (ident p))))

    keep2 : (U : Small.Region) (x : X) →
      Small.constEnv2 U x ≡ refine2 U (Large.constEnv2 U x)
    keep2 U x i = Small.env2 (keep1 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison1 p) x i)

    pair2 : (U : Small.Region) →
      NormalizedMap (Large.constEnv2 U) (Small.constEnv2 U)
    pair2 U = refine2 U , keep2 U

    source2 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env2 V) →
      Small.restrictEnv2 i (refine2 V e) ≡ refine2 U (Large.restrictEnv2 i e)
    source2 i e = refl

    sourcePair2 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv2 V) (Small.constEnv2 V)
        (Small.restrictEnv2 i) (pair2 V)
      ≡ strictPrecomposeNormalized (Large.constEnv2 V) (Large.restrictEnv2 i)
        (Small.constEnv2 U) (pair2 U)
    sourcePair2 i = refl

    point2 : (U : Small.Region) (e : Large.Env2 U) (p : C) (u : U p) →
      Small.at2 (refine2 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at2 e p u)
    point2 U e p u = refl

    keepPoint2 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at2 (keep2 U x i) p u) ≡ refl
    keepPoint2 U x p u = refl
