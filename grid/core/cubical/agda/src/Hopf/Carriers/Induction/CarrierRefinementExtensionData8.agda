{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData8 where

-- Carrier-change matching layer 8 with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData8 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataLocalIdentity7 as Identities
import Hopf.Foundations.NormalizedIdentityPrecomposition as Pre
import Hopf.Carriers.Induction.CarrierRefinementNormalizationIdentity7 as NormalIdentities
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Induction.CarrierRefinementExtensionData7 as Previous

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
    using (Region; Below; Include; Sec; module Target; constEnv7; localEnv7; Env8; env8; lowerEnv8; pathEnv8; at8; constEnv8; restrictEnv8)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim
    K propK insideK X
    using (Region; Below; Include; Sec; module Target; constEnv7; localEnv7; Env8; env8; lowerEnv8; pathEnv8; at8; constEnv8; restrictEnv8)
  module Target = Small.Target
  module SmallIdentity = Identities.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (localPair)
  module LargeIdentity = Identities.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (constantToLocalUnit)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (refine7; keep7; pair7; source7; sourcePair7; point7; keepPoint7)
    open Prior public
    module Normal = NormalIdentities.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (restrictKeepReverseIdentity; localKeepReverseIdentity)

    localBefore7 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv7 (Small.Below p))
    localBefore7 p = Pre.Construction.result
      (Target.const9 (K p) {X = X}) (Large.constEnv7 (Small.Below p))
      (Small.constEnv7 (Small.Below p)) (Large.localEnv7 p)
      (LargeIdentity.constantToLocalUnit p) (pair7 (Small.Below p))

    localAfter7 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv7 (Small.Below p))
    localAfter7 p = strictPrecomposeNormalized
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (Small.constEnv7 (Small.Below p)) (SmallIdentity.localPair p)

    abstract
      localComparison7 : (p : C) → localBefore7 p ≡ localAfter7 p
      localComparison7 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv7 (Small.Below p)) (localBefore7 p) (localAfter7 p)

    localPath7 : (p : C) (s : Large.Sec (K p)) →
      refine7 (Small.Below p) (Large.localEnv7 p s)
      ≡ Small.localEnv7 p (Target.res9 (j p) {X = X} s)
    localPath7 p s = cong (λ pair → fst pair s) (localComparison7 p)

    refine8 : (U : Small.Region) → Large.Env8 U → Small.Env8 U
    refine8 U e = Small.env8 (refine7 U (Large.lowerEnv8 e))
      (λ p r u → cong (refine7 (Small.Below p)) (Large.pathEnv8 e p r u)
        ∙ localPath7 p (Large.at8 e p (u p (ident p))))

    keep8 : (U : Small.Region) (x : X) →
      Small.constEnv8 U x ≡ refine8 U (Large.constEnv8 U x)
    keep8 U x i = Small.env8 (keep7 U x i)
      (λ p r u → Id.castPath
        (Id.apply (λ path → path i)
          (Normal.restrictKeepReverseIdentity {U = Small.Below p} {V = U}
            (λ q h → u q (weak h)) x))
        (Normal.localKeepReverseIdentity U x p (u p (ident p)) i)
        (normalizedComparisonLeftUnit (localComparison7 p) x i))

    pair8 : (U : Small.Region) →
      NormalizedMap (Large.constEnv8 U) (Small.constEnv8 U)
    pair8 U = refine8 U , keep8 U

    source8 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env8 V) →
      Small.restrictEnv8 i (refine8 V e) ≡ refine8 U (Large.restrictEnv8 i e)
    source8 i e = refl

    sourcePair8 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv8 V) (Small.constEnv8 V)
        (Small.restrictEnv8 i) (pair8 V)
      ≡ strictPrecomposeNormalized (Large.constEnv8 V) (Large.restrictEnv8 i)
        (Small.constEnv8 U) (pair8 U)
    sourcePair8 i = refl

    point8 : (U : Small.Region) (e : Large.Env8 U) (p : C) (u : U p) →
      Small.at8 (refine8 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at8 e p u)
    point8 U e p u = refl

    keepPoint8 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at8 (keep8 U x i) p u) ≡ refl
    keepPoint8 U x p u = refl
