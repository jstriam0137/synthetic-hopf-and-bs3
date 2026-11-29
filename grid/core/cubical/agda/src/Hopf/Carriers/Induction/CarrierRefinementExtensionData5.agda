{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementExtensionData5 where

-- Carrier-change matching layer 5 with full constant normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; compareNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierExtensionData5 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData4 as Previous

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
      using (refine4; keep4; pair4; source4; sourcePair4; point4; keepPoint4)
    open Prior public

    localBefore4 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv4 (Small.Below p))
    localBefore4 p = (λ s → refine4 (Small.Below p) (Large.localEnv4 p s)) ,
      keep4 (Small.Below p)

    localAfter4 : (p : C) → NormalizedMap (Target.const9 (K p) {X = X})
      (Small.constEnv4 (Small.Below p))
    localAfter4 p = (λ s → Small.localEnv4 p (Target.res9 (j p) {X = X} s)) ,
      (λ x → refl)

    abstract
      localComparison4 : (p : C) → localBefore4 p ≡ localAfter4 p
      localComparison4 p = compareNormalized
        (Target.const9 (K p) {X = X} , solidK p)
        (Small.constEnv4 (Small.Below p)) (localBefore4 p) (localAfter4 p)

    localPath4 : (p : C) (s : Large.Sec (K p)) →
      refine4 (Small.Below p) (Large.localEnv4 p s)
      ≡ Small.localEnv4 p (Target.res9 (j p) {X = X} s)
    localPath4 p s = cong (λ pair → fst pair s) (localComparison4 p)

    refine5 : (U : Small.Region) → Large.Env5 U → Small.Env5 U
    refine5 U e = Small.env5 (refine4 U (Large.lowerEnv5 e))
      (λ p r u → cong (refine4 (Small.Below p)) (Large.pathEnv5 e p r u)
        ∙ localPath4 p (Large.at5 e p (u p (ident p))))

    keep5 : (U : Small.Region) (x : X) →
      Small.constEnv5 U x ≡ refine5 U (Large.constEnv5 U x)
    keep5 U x i = Small.env5 (keep4 U x i)
      (λ p r u → normalizedComparisonLeftUnit (localComparison4 p) x i)

    pair5 : (U : Small.Region) →
      NormalizedMap (Large.constEnv5 U) (Small.constEnv5 U)
    pair5 U = refine5 U , keep5 U

    source5 : {U V : Small.Region} (i : Small.Include U V) (e : Large.Env5 V) →
      Small.restrictEnv5 i (refine5 V e) ≡ refine5 U (Large.restrictEnv5 i e)
    source5 i e = refl

    sourcePair5 : {U V : Small.Region} (i : Small.Include U V) →
      postcomposeNormalized (Large.constEnv5 V) (Small.constEnv5 V)
        (Small.restrictEnv5 i) (pair5 V)
      ≡ strictPrecomposeNormalized (Large.constEnv5 V) (Large.restrictEnv5 i)
        (Small.constEnv5 U) (pair5 U)
    sourcePair5 i = refl

    point5 : (U : Small.Region) (e : Large.Env5 U) (p : C) (u : U p) →
      Small.at5 (refine5 U e) p u ≡ Target.res9 (j p) {X = X} (Large.at5 e p u)
    point5 U e p u = refl

    keepPoint5 : (U : Small.Region) (x : X) (p : C) (u : U p) →
      (λ i → Small.at5 (keep5 U x i) p u) ≡ refl
    keepPoint5 U x p u = refl
