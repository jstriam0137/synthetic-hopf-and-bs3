{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData4 where

-- Carrier-change matching layer 4 with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData3 as Previous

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
      using (refine3; keep3; pair3; source3; sourcePair3; point3; keepPoint3)
    open Prior public

    localBefore3 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv3 (Small.Below p))
    localBefore3 p = (λ s → refine3 (Small.Below p) (Large.localEnv3 p s)) ,
      keep3 (Small.Below p)

    localAfter3 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv3 (Small.Below p))
    localAfter3 p = (λ s → Small.localEnv3 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison3 : (p : C) → localBefore3 p ≡ localAfter3 p
      localComparison3 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv3 (Small.Below p)) (localBefore3 p) (localAfter3 p)

    localPath3 : (p : C) (s : Large.Sec (K p)) →
      refine3 (Small.Below p) (Large.localEnv3 p s)
      ≡ Small.localEnv3 p (Target.res9 (j p) {X = X} s)
    localPath3 p s = cong (λ pair → fst pair s) (localComparison3 p)

    refine4 : (U : Small.Region) → Large.Env4 U → Small.Env4 U
    refine4 U e = Small.env4 (refine3 U (Large.lowerEnv4 e))
      (λ p r u → cong (refine3 (Small.Below p)) (Large.pathEnv4 e p r u)
        ∙ localPath3 p (Large.at4 e p (u p (ident p))))

    keep4 : (U : Small.Region) (x : X) →
      Small.constEnv4 U x ≡ refine4 U (Large.constEnv4 U x)
    keep4 U x i = Small.env4 (keep3 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison3 p) x i)

    pair4 : (U : Small.Region) →
      NormalizedMap (Large.constEnv4 U) (Small.constEnv4 U)
    pair4 U = refine4 U , keep4 U

    source4 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env4 V) →
      Small.restrictEnv4 i (refine4 V e) ≡ refine4 U (Large.restrictEnv4 i e)
    source4 i e = refl

    sourcePair4 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv4 V) (Small.constEnv4 V)
        (Small.restrictEnv4 i) (pair4 V)
      ≡ strictPrecomposeNormalized (Large.constEnv4 V) (Large.restrictEnv4 i)
        (Small.constEnv4 U) (pair4 U)
    sourcePair4 i = refl

    point4 : (U : Small.Region) (e : Large.Env4 U) (p : C) (u : U p) →
      Small.at4 (refine4 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at4 e p u)
    point4 U e p u = refl

    keepPoint4 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at4 (keep4 U x i) p u) ≡ refl
    keepPoint4 U x p u = refl
