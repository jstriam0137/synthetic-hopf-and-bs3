{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData1 where

-- An environment contains actual carrier sections and actual paths among
-- their restrictions. It is not asserted to be a proposition.  Only the
-- combinatorial programs used to construct it have the hProp property.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData1 as Programs
import Hopf.Cochains.BoundedCochains as Core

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

  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram1; canonicalTotal1; mapTotal1; restrictTotal1; totalProp1)
  open P public using (Region; Ambient; Image; Include; Inc; Certificate; Below)
  module Target = Core.Construction D tf tl tw dim using (Cochain9; const9; res9)
  Sec : Ambient → Type ℓ
  Sec V = Target.Cochain9 V X

  record Env1 (U : Region) : Type ℓ where
    constructor env1
    field at1 : (p : C) → U p → Sec (T p)
  open Env1 public

  restrictEnv1 : {U V : Region} → Include U V → Env1 V → Env1 U
  restrictEnv1 j e = env1 (λ p u → at1 e p (j p u))

  makeEnv1 : (U : Region) (V : Ambient) → P.TotalProgram1 U V → Sec V → Env1 U
  makeEnv1 U V pair s = env1 (λ p u → Target.res9 (fst pair p u) {X = X} s)

  localEnv1 : (p : C) → Sec (T p) → Env1 (Below p)
  localEnv1 p s = makeEnv1 (Below p) (T p)
    (P.canonicalTotal1 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv1 : (U : Region) → X → Env1 U
  constEnv1 U x = env1 (λ p u → Target.const9 (T p) {X = X} x)

  makePair1 : (U : Region) (V : Ambient) → P.TotalProgram1 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv1 U)
  makePair1 U V pair = makeEnv1 U V pair , (λ x → refl)

  makeAmbient1 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram1 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv1 U) (makePair1 U V pair) ≡ makePair1 U W (P.mapTotal1 j pair)
  makeAmbient1 U j pair = refl

  restrictPair1 : {U V : Region} → Include U V →
    NormalizedMap (constEnv1 V) (constEnv1 U)
  restrictPair1 j = restrictEnv1 j , (λ x → refl)

  abstract
    makeSource1 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram1 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv1 V) (constEnv1 U)
        (makePair1 V W pair) (restrictPair1 j)
      ≡ makePair1 U W (P.restrictTotal1 j pair)
    makeSource1 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv1 j (fst (makePair1 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)
