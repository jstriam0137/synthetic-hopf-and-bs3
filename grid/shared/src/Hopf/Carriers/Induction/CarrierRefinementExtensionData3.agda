{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData3 where

-- A second carrier-change matching layer with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData3 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData2 as Previous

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
  module Target = Small.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (refine1; keep1; pair1; localComparison1; localPath1; refine2; keep2; pair2;
        source2; sourcePair2; point2; keepPoint2)
    open Prior public

    localBefore2 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv2 (Small.Below p))
    localBefore2 p = (λ s → refine2 (Small.Below p) (Large.localEnv2 p s)) ,
      keep2 (Small.Below p)

    localAfter2 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv2 (Small.Below p))
    localAfter2 p = (λ s → Small.localEnv2 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison2 : (p : C) → localBefore2 p ≡ localAfter2 p
      localComparison2 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv2 (Small.Below p)) (localBefore2 p) (localAfter2 p)

    localPath2 : (p : C) (s : Large.Sec (K p)) →
      refine2 (Small.Below p) (Large.localEnv2 p s)
      ≡ Small.localEnv2 p (Target.res9 (j p) {X = X} s)
    localPath2 p s = cong (λ pair → fst pair s) (localComparison2 p)

    refine3 : (U : Small.Region) → Large.Env3 U → Small.Env3 U
    refine3 U e = Small.env3 (refine2 U (Large.lowerEnv3 e))
      (λ p r u → cong (refine2 (Small.Below p)) (Large.pathEnv3 e p r u)
        ∙ localPath2 p (Large.at3 e p (u p (ident p))))

    keep3 : (U : Small.Region) (x : X) →
      Small.constEnv3 U x ≡ refine3 U (Large.constEnv3 U x)
    keep3 U x i = Small.env3 (keep2 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison2 p) x i)

    pair3 : (U : Small.Region) →
      NormalizedMap (Large.constEnv3 U) (Small.constEnv3 U)
    pair3 U = refine3 U , keep3 U

    source3 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env3 V) →
      Small.restrictEnv3 i (refine3 V e) ≡ refine3 U (Large.restrictEnv3 i e)
    source3 i e = refl

    sourcePair3 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv3 V) (Small.constEnv3 V)
        (Small.restrictEnv3 i) (pair3 V)
      ≡ strictPrecomposeNormalized (Large.constEnv3 V) (Large.restrictEnv3 i)
        (Small.constEnv3 U) (pair3 U)
    sourcePair3 i = refl

    point3 : (U : Small.Region) (e : Large.Env3 U) (p : C) (u : U p) →
      Small.at3 (refine3 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at3 e p u)
    point3 U e p u = refl

    keepPoint3 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at3 (keep3 U x i) p u) ≡ refl
    keepPoint3 U x p u = refl
