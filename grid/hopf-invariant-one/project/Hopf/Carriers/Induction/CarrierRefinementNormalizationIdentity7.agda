{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementNormalizationIdentity7 where

-- Reuse the already checked normalized source law and point constancy.
-- Fresh-interval extraction keeps their constructor certificates
-- transparent, avoiding a new expansion of the whole lower reader.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityComposition as IdComposition
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataLocalIdentity7 as LocalIdentity
import Hopf.Carriers.Induction.CarrierRefinementExtensionData7 as Refinement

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
    using (Region; Include; Below; constEnv7; localEnv7; restrictEnv7; at7; module Target)
  module Target = Small.Target using (const9)
  module Local = LocalIdentity.Construction C D pr le weak rank ident tf tl tw dim
    T propT insideT X using (localUnitIdentity)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (keep7; sourcePair7; keepPoint7)

    restrictKeepIdentity : {U V : Small.Region} (inclusion : Small.Include U V) (x : X) →
      Id.Identity (λ k → Small.restrictEnv7 {U = U} {V = V} inclusion (R.keep7 V x k))
        (R.keep7 U x)
    restrictKeepIdentity {U = U} {V = V} inclusion x = lineIdentity i1
      where
      lineIdentity : (i : I) →
        Id.Identity (λ k → Small.restrictEnv7 {U = U} {V = V} inclusion (R.keep7 V x k))
          (snd (R.sourcePair7 {U = U} {V = V} inclusion i) x)
      lineIdentity i = Id.identity

    pointKeepIdentity : (U : Small.Region) (x : X) (p : C) (u : U p) (k : I) →
      Id.Identity (Small.at7 (R.keep7 U x k) p u) (Target.const9 (T p) {X = X} x)
    pointKeepIdentity U x p u k = Id.apply (λ path → path k) (lineIdentity i1)
      where
      lineIdentity : (i : I) →
        Id.Identity (λ k → Small.at7 (R.keep7 U x k) p u)
          (R.keepPoint7 U x p u i)
      lineIdentity i = Id.identity

    localKeepIdentity : (U : Small.Region) (x : X) (p : C) (u : U p) (k : I) →
      Id.Identity (Small.localEnv7 p (Small.at7 (R.keep7 U x k) p u))
        (Small.constEnv7 (Small.Below p) x)
    localKeepIdentity U x p u k = IdComposition.compose
      (Id.apply (Small.localEnv7 p) (pointKeepIdentity U x p u k))
      (Id.apply (λ function → function x) (Local.localUnitIdentity p))

    restrictKeepReverseIdentity : {U V : Small.Region} (inclusion : Small.Include U V) (x : X) →
      Id.Identity (R.keep7 U x)
        (λ k → Small.restrictEnv7 {U = U} {V = V} inclusion (R.keep7 V x k))
    restrictKeepReverseIdentity {U = U} {V = V} inclusion x = lineIdentity i0
      where
      lineIdentity : (i : I) → Id.Identity (R.keep7 U x)
        (Right.rightPath (restrictKeepIdentity {U = U} {V = V} inclusion x) i)
      lineIdentity i = Id.identity

    localKeepReverseIdentity : (U : Small.Region) (x : X) (p : C) (u : U p) (k : I) →
      Id.Identity (Small.constEnv7 (Small.Below p) x)
        (Small.localEnv7 p (Small.at7 (R.keep7 U x k) p u))
    localKeepReverseIdentity U x p u k = lineIdentity i0
      where
      lineIdentity : (i : I) → Id.Identity (Small.constEnv7 (Small.Below p) x)
        (Right.rightPath (localKeepIdentity U x p u k) i)
      lineIdentity i = Id.identity
