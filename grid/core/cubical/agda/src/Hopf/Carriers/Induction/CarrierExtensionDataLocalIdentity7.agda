{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataLocalIdentity7 where

-- The fresh interval exposes the already checked constant normalization.
-- Its transparent constructor is a conversion certificate, not a path
-- elimination rule or an irrelevance assumption.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (X : Type ℓ)
  where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X
    using (Region; Include; Below; localEnv7; constEnv7; makePair7; restrictEnv7; restrictPair7; module Target; module P)
  module P = E.P using (canonicalTotal7; insideImage)
  module Target = E.Target using (const9)

  localPair : (p : C) → NormalizedMap (Target.const9 (T p) {X = X})
    (E.constEnv7 (E.Below p))
  localPair p = E.makePair7 (E.Below p) (T p)
    (P.canonicalTotal7 (E.Below p) (T p) (propT p) (P.insideImage p))

  localUnitIdentity : (p : C) →
    Id.Identity (λ x → E.localEnv7 p (Target.const9 (T p) {X = X} x))
      (E.constEnv7 (E.Below p))
  localUnitIdentity p = lineIdentity i1
    where
    pair = localPair p
    lineIdentity : (i : I) →
      Id.Identity (λ x → snd pair x i) (E.constEnv7 (E.Below p))
    lineIdentity i = Id.identity

  restrictUnitIdentity : {U V : E.Region} (inclusion : E.Include U V) →
    Id.Identity (λ x → E.restrictEnv7 {U = U} {V = V} inclusion (E.constEnv7 V x))
      (E.constEnv7 U)
  restrictUnitIdentity {U = U} {V = V} inclusion = lineIdentity i1
    where
    lineIdentity : (i : I) →
      Id.Identity (λ x → snd (E.restrictPair7 {U = U} {V = V} inclusion) x i)
        (E.constEnv7 U)
    lineIdentity i = Id.identity

  constantToLocalUnit : (p : C) →
    Id.Identity (E.constEnv7 (E.Below p))
      (λ x → E.localEnv7 p (Target.const9 (T p) {X = X} x))
  constantToLocalUnit p = lineIdentity i1
    where
    lineIdentity : (i : I) →
      Id.Identity (E.constEnv7 (E.Below p)) (λ x → snd (localPair p) x i)
    lineIdentity i = Id.identity
