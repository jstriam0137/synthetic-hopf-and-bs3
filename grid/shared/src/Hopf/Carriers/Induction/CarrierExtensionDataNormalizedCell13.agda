{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell13 where

-- Export the next environment-cell constructor with already checked
-- source and ambient endpoint certificates. Both casts compute on the
-- ordinary Identity constructor, retaining the original congruence path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
import Hopf.Carriers.Induction.CarrierExtensionData13 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity13 as Source
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity13 as Ambient
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityPathMap as Operations
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity13 as Constants
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)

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
  (X : Type ℓ) where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X
    using (Region; Ambient; Include; Certificate; Below; Sec; Env13;
      restrictEnv13; makeEnv13; localEnv13; makePair13; constEnv13; module P; module Target)
  open E public
  module S = Source.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity13)
  module A = Ambient.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity13)

  module K = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (restriction13; normalizationIdentity13)

  module Restricted {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram13 V W) where
    constantIdentity : (x : X) → Identity.Identity (constEnv13 U x)
      (restrictEnv13 {U = U} {V = V} j
        (makeEnv13 V W pair (Target.const9 W {X = X} x)))
    constantIdentity x = IdComp.compose (K.restriction13 {U = U} {V = V} j x)
      (Identity.apply (restrictEnv13 {U = U} {V = V} j)
        (Identity.apply (λ f → f pair) (K.normalizationIdentity13 V W x)))

    normalized : NormalizedMap (Target.const9 W {X = X}) (constEnv13 U)
    normalized = (λ s → restrictEnv13 {U = U} {V = V} j (makeEnv13 V W pair s)) ,
      (λ x → Right.rightPath (constantIdentity x))

    certificate : Identity.Identity normalized
      (makePair13 U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.pairIdentity
      {A = Sec W → Env13 U}
      {B = λ f → (x : X) → constEnv13 U x ≡ f (Target.const9 W {X = X} x)}
      (S.sourceIdentity13 {U = U} {V = V} j W pair)
      (snd normalized)
      (snd (makePair13 U W (P.restrictTotal13 {U = U} {V = V} {W = W} j pair)))
      Identity.identity

  module Cell13 (U : Region) (V : Ambient) (pair : P.TotalProgram13 U V)
    (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P.TotalProgram13 (Below p) V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv13 (Below p))}
      (makePair13 (Below p) V)
      (P.restrictTotal13 {U = Below p} {V = U} {W = V}
        (P.includeFaces {U = U} {p = p} u) pair)
      (P.mapTotal13 {U = Below p} {V = T p} {W = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p)))
      (Restricted.normalized {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V pair)
      (strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 {U = T p} {V = V}
          (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u) {X = X})
        (constEnv13 (Below p))
        (makePair13 (Below p) (T p)
          (P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p))))
      (Identity.reverse (Restricted.certificate {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V pair))
      (Identity.reverse (A.ambientIdentity13 (Below p) {V = T p} {W = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (P.canonicalTotal13 (Below p) (T p) (propT p) (P.insideImage p))))
  open Cell13 public using () renaming (mapPath to normalizedCell13)
