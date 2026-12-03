{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData6 where

-- Carrier-change matching layer 6 with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData6 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData5 as Previous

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
      using (refine5; keep5; pair5; source5; sourcePair5; point5; keepPoint5)
    open Prior public

    localBefore5 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv5 (Small.Below p))
    localBefore5 p = (λ s → refine5 (Small.Below p) (Large.localEnv5 p s)) ,
      keep5 (Small.Below p)

    localAfter5 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv5 (Small.Below p))
    localAfter5 p = (λ s → Small.localEnv5 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison5 : (p : C) → localBefore5 p ≡ localAfter5 p
      localComparison5 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv5 (Small.Below p)) (localBefore5 p) (localAfter5 p)

    localPath5 : (p : C) (s : Large.Sec (K p)) →
      refine5 (Small.Below p) (Large.localEnv5 p s)
      ≡ Small.localEnv5 p (Target.res9 (j p) {X = X} s)
    localPath5 p s = cong (λ pair → fst pair s) (localComparison5 p)

    refine6 : (U : Small.Region) → Large.Env6 U → Small.Env6 U
    refine6 U e = Small.env6 (refine5 U (Large.lowerEnv6 e))
      (λ p r u → cong (refine5 (Small.Below p)) (Large.pathEnv6 e p r u)
        ∙ localPath5 p (Large.at6 e p (u p (ident p))))

    keep6 : (U : Small.Region) (x : X) →
      Small.constEnv6 U x ≡ refine6 U (Large.constEnv6 U x)
    keep6 U x i = Small.env6 (keep5 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison5 p) x i)

    pair6 : (U : Small.Region) →
      NormalizedMap (Large.constEnv6 U) (Small.constEnv6 U)
    pair6 U = refine6 U , keep6 U

    source6 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env6 V) →
      Small.restrictEnv6 i (refine6 V e) ≡ refine6 U (Large.restrictEnv6 i e)
    source6 i e = refl

    sourcePair6 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv6 V) (Small.constEnv6 V)
        (Small.restrictEnv6 i) (pair6 V)
      ≡ strictPrecomposeNormalized (Large.constEnv6 V) (Large.restrictEnv6 i)
        (Small.constEnv6 U) (pair6 U)
    sourcePair6 i = refl

    point6 : (U : Small.Region) (e : Large.Env6 U) (p : C) (u : U p) →
      Small.at6 (refine6 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at6 e p u)
    point6 U e p u = refl

    keepPoint6 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at6 (keep6 U x i) p u) ≡ refl
    keepPoint6 U x p u = refl
