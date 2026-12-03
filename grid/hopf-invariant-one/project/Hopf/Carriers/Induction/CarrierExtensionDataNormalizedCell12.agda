{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedCell12 where

-- Export the next environment-cell constructor with already checked
-- source and ambient endpoint certificates. Both casts compute on the
-- ordinary Identity constructor, retaining the original congruence path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
import Hopf.Carriers.Induction.CarrierExtensionData12 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity12 as Source
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity12 as Ambient
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Carriers.Induction.CarrierExtensionDataConstantIdentity12 as Constants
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
    using (Region; Ambient; Include; Certificate; Below; Sec; Env12;
      restrictEnv12; makeEnv12; localEnv12; makePair12; constEnv12; module P; module Target)
  open E public
  module S = Source.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity12)
  module A = Ambient.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity12)

  module K = Constants.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (restriction12; normalizationIdentity12)

  module Restricted {U V : Region} (j : Include U V) (W : Ambient)
    (pair : P.TotalProgram12 V W) where
    constantIdentity : (x : X) → Identity.Identity (constEnv12 U x)
      (restrictEnv12 {U = U} {V = V} j
        (makeEnv12 V W pair (Target.const9 W {X = X} x)))
    constantIdentity x = IdComp.compose (K.restriction12 {U = U} {V = V} j x)
      (Identity.apply (restrictEnv12 {U = U} {V = V} j)
        (Identity.apply (λ f → f pair) (K.normalizationIdentity12 V W x)))

    normalized : NormalizedMap (Target.const9 W {X = X}) (constEnv12 U)
    normalized = (λ s → restrictEnv12 {U = U} {V = V} j (makeEnv12 V W pair s)) ,
      (λ x → Identity.identityToPath (constantIdentity x))

    certificate : Identity.Identity normalized
      (makePair12 U W (P.restrictTotal12 {U = U} {V = V} {W = W} j pair))
    certificate = IdComp.pairIdentity
      {A = Sec W → Env12 U}
      {B = λ f → (x : X) → constEnv12 U x ≡ f (Target.const9 W {X = X} x)}
      (S.sourceIdentity12 {U = U} {V = V} j W pair)
      (snd normalized)
      (snd (makePair12 U W (P.restrictTotal12 {U = U} {V = V} {W = W} j pair)))
      Identity.identity

  module Cell12 (U : Region) (V : Ambient) (pair : P.TotalProgram12 U V)
    (p : C) (u : Certificate U p) = Operations.PathMap
      {A = P.TotalProgram12 (Below p) V}
      {B = NormalizedMap (Target.const9 V {X = X}) (constEnv12 (Below p))}
      (makePair12 (Below p) V)
      (P.restrictTotal12 {U = Below p} {V = U} {W = V}
        (P.includeFaces {U = U} {p = p} u) pair)
      (P.mapTotal12 {U = Below p} {V = T p} {W = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p)))
      (Restricted.normalized {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V pair)
      (strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 {U = T p} {V = V}
          (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u) {X = X})
        (constEnv12 (Below p))
        (makePair12 (Below p) (T p)
          (P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p))))
      (Identity.reverse (Restricted.certificate {U = Below p} {V = U}
        (P.includeFaces {U = U} {p = p} u) V pair))
      (Identity.reverse (A.ambientIdentity12 (Below p) {V = T p} {W = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (P.canonicalTotal12 (Below p) (T p) (propT p) (P.insideImage p))))
  open Cell12 public using () renaming (mapPath to normalizedCell12)
