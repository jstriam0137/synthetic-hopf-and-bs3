{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData7 where

-- Carrier-change matching layer 7 with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData6 as Previous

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
    using (Region; Below; Include; Sec; module Target; constEnv6; localEnv6; Env7; env7; lowerEnv7; pathEnv7; at7; constEnv7; restrictEnv7)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim
    K propK insideK X
    using (Region; Below; Include; Sec; module Target; constEnv6; localEnv6; Env7; env7; lowerEnv7; pathEnv7; at7; constEnv7; restrictEnv7)
  module Target = Small.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (refine6; keep6; pair6; source6; sourcePair6; point6; keepPoint6)
    open Prior public

    localBefore6 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv6 (Small.Below p))
    localBefore6 p = (λ s → refine6 (Small.Below p) (Large.localEnv6 p s)) ,
      keep6 (Small.Below p)

    localAfter6 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv6 (Small.Below p))
    localAfter6 p = (λ s → Small.localEnv6 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison6 : (p : C) → localBefore6 p ≡ localAfter6 p
      localComparison6 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv6 (Small.Below p)) (localBefore6 p) (localAfter6 p)

    localPath6 : (p : C) (s : Large.Sec (K p)) →
      refine6 (Small.Below p) (Large.localEnv6 p s)
      ≡ Small.localEnv6 p (Target.res9 (j p) {X = X} s)
    localPath6 p s = cong (λ pair → fst pair s) (localComparison6 p)

    refine7 : (U : Small.Region) → Large.Env7 U → Small.Env7 U
    refine7 U e = Small.env7 (refine6 U (Large.lowerEnv7 e))
      (λ p r u → cong (refine6 (Small.Below p)) (Large.pathEnv7 e p r u)
        ∙ localPath6 p (Large.at7 e p (u p (ident p))))

    keep7 : (U : Small.Region) (x : X) →
      Small.constEnv7 U x ≡ refine7 U (Large.constEnv7 U x)
    keep7 U x i = Small.env7 (keep6 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison6 p) x i)

    pair7 : (U : Small.Region) →
      NormalizedMap (Large.constEnv7 U) (Small.constEnv7 U)
    pair7 U = refine7 U , keep7 U

    source7 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env7 V) →
      Small.restrictEnv7 i (refine7 V e) ≡ refine7 U (Large.restrictEnv7 i e)
    source7 i e = refl

    sourcePair7 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv7 V) (Small.constEnv7 V)
        (Small.restrictEnv7 i) (pair7 V)
      ≡ strictPrecomposeNormalized (Large.constEnv7 V) (Large.restrictEnv7 i)
        (Small.constEnv7 U) (pair7 U)
    sourcePair7 i = refl

    point7 : (U : Small.Region) (e : Large.Env7 U) (p : C) (u : U p) →
      Small.at7 (refine7 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at7 e p u)
    point7 U e p u = refl

    keepPoint7 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at7 (keep7 U x i) p u) ≡ refl
    keepPoint7 U x p u = refl
