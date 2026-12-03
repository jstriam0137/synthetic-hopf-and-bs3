{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataCellInterface9 where

-- Export the next environment-cell constructor with already checked
-- source and ambient endpoint certificates. Both casts compute on the
-- ordinary Identity constructor, retaining the original congruence path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
import Hopf.Carriers.Induction.CarrierExtensionData9 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataSourceIdentity9 as Source
import Hopf.Carriers.Induction.CarrierExtensionDataAmbientIdentity9 as Ambient
import Hopf.Foundations.InductiveIdentity as Identity
import Hopf.Foundations.InductiveIdentityPathMap as Operations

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
    using (Region; Ambient; Include; Certificate; Below; Sec; Env9;
      restrictEnv9; makeEnv9; localEnv9; module P; module Target)
  open E public
  module S = Source.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (sourceIdentity9)
  module A = Ambient.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (ambientIdentity9)

  module Cell9 (U : Region) (V : Ambient) (pair : P.TotalProgram9 U V)
    (p : C) (u : Certificate U p) (s : Sec V) = Operations.PathMap
      {A = P.TotalProgram9 (Below p) V} {B = Env9 (Below p)}
      (λ program → makeEnv9 (Below p) V program s)
      (P.restrictTotal9 {U = Below p} {V = U} {W = V}
        (P.includeFaces {U = U} {p = p} u) pair)
      (P.mapTotal9 {U = Below p} {V = T p} {W = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
        (P.canonicalTotal9 (Below p) (T p) (propT p) (P.insideImage p)))
      (restrictEnv9 {U = Below p} {V = U} (P.includeFaces {U = U} {p = p} u)
        (makeEnv9 U V pair s))
      (localEnv9 p (Target.res9 {U = T p} {V = V}
        (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u) {X = X} s))
      (Identity.reverse (Identity.apply (λ f → f s)
        (S.sourceIdentity9 {U = Below p} {V = U}
          (P.includeFaces {U = U} {p = p} u) V pair)))
      (Identity.reverse (Identity.apply (λ normalized → fst normalized s)
        (A.ambientIdentity9 (Below p) {V = T p} {W = V}
          (P.cellInclusion {U = U} {V = V} (fst pair) {p = p} u)
          (P.canonicalTotal9 (Below p) (T p) (propT p) (P.insideImage p)))))
  open Cell9 public using () renaming (mapPath to makeCell9)
