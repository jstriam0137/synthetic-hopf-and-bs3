{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Frames.CarrierRefinementEvaluation8 where

-- Assemble normalized local cell comparisons over their prescribed
-- lower-reader path. No solidity is required of the source region.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized; restrictComposite)
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Carriers.Boundary.Frames.CochainPathComposition8 as CochainComposition
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedIdentityPackagePrecomposition as PackagePre
open import Hopf.Carriers.Base.CarrierNaturality using (Package)
import Hopf.Carriers.Boundary.Frames.Normal8 as Point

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

  module P = Point.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  open P public using (module RK; module RT; module S; module Target)
  open P public using (all)

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Q = P.Solid solidT solidK
    open Q public using (module Small; module Large; module Phi; module Loc; composite; point; normalAll)

    interpolation8 : (m : Small.Model8) (n : Large.Model8) (U : S.Region) →
      I → NormalizedMap (RK.E.constEnv8 U) (S.const8 U {X = X})
    interpolation8 m n U i = point m n U i ,
      (λ x j → S.res8 {U = U} {V = all} (λ _ _ → tt*) {X = X} (normalAll m n i x j))

    startNormal8 : (m : Small.Model8) (n : Large.Model8) (U : S.Region) →
      snd (composite m U) ≡ snd (interpolation8 m n U i0)
    startNormal8 m n U i x = restrictComposite
      (S.res8 {U = U} {V = all} (λ _ _ → tt*) {X = X})
      (Small.keepEnv8 m all x)
      (cong (Small.readEnv8 m all) (Phi.keep8 all x))
      (CochainComposition.Construction.compositionAgrees C pr le weak rank X all
        (Small.keepEnv8 m all x) (cong (Small.readEnv8 m all) (Phi.keep8 all x))) i

    readerComparison8 : (m : Small.Model8) (n : Large.Model8) (U : S.Region) →
      composite m U ≡ Large.readEnvPair8 n U
    readerComparison8 m n U = adjustStart (startNormal8 m n U)
      (λ i → interpolation8 m n U i)
