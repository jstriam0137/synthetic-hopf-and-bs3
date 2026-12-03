{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData2 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData2 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData1 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env1; at1; restrictEnv1; makeEnv1; localEnv1; constEnv1; makePair1; makeAmbient1; makeSource1)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram2; canonicalTotal2; mapTotal2; restrictTotal2; totalProp2; lowerProgram2; cellProgram2; totalProp1; canonicalTotal1)

  record Env2 (U : Region) : Type ℓ where
    constructor env2
    field
      lowerEnv2 : Env1 U
      pathEnv2 : (p : C) → rank p ≡ 1 → (u : Certificate U p) →
        restrictEnv1 (P.includeFaces u) lowerEnv2
        ≡ localEnv1 p (at1 lowerEnv2 p (u p (ident p)))
  open Env2 public

  at2 : {U : Region} → Env2 U → (p : C) → U p → Sec (T p)
  at2 e = at1 (lowerEnv2 e)

  restrictEnv2 : {U V : Region} → Include U V → Env2 V → Env2 U
  restrictEnv2 j e = env2 (restrictEnv1 j (lowerEnv2 e))
    (λ p r u → pathEnv2 e p r (P.mapCertificate j u))

  makeEnv2 : (U : Region) (V : Ambient) → P.TotalProgram2 U V → Sec V → Env2 U
  makeEnv2 U V pair s = env2
    (makeEnv1 U V (fst pair , P.lowerProgram2 (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv1 (Below p) V program s)
      (P.cellProgram2 (snd pair) p r u))

  localEnv2 : (p : C) → Sec (T p) → Env2 (Below p)
  localEnv2 p s = makeEnv2 (Below p) (T p)
    (P.canonicalTotal2 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv2 : (U : Region) → X → Env2 U
  constEnv2 U x = env2 (constEnv1 U x) (λ p r u → refl)

  makePair2 : (U : Region) (V : Ambient) → P.TotalProgram2 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv2 U)
  makePair2 U V pair = makeEnv2 U V pair , (λ x → refl)

  makeAmbient2 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram2 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv2 U) (makePair2 U V pair) ≡ makePair2 U W (P.mapTotal2 j pair)
  makeAmbient2 U j pair = refl

  restrictPair2 : {U V : Region} → Include U V →
    NormalizedMap (constEnv2 V) (constEnv2 U)
  restrictPair2 j = restrictEnv2 j , (λ x → refl)

  abstract
    makeSource2 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram2 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv2 V) (constEnv2 U)
        (makePair2 V W pair) (restrictPair2 j)
      ≡ makePair2 U W (P.restrictTotal2 j pair)
    makeSource2 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv2 j (fst (makePair2 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair2 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv2 U)
  canonicalPair2 U V propV image = makePair2 U V (P.canonicalTotal2 U V propV image)

  canonicalAmbient2 : (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv2 U) (canonicalPair2 U V propV image)
    ≡ canonicalPair2 U W propW (P.composeImage j image)
  canonicalAmbient2 U {V = V} {W = W} propV propW j image =
    cong (makePair2 U W) (P.totalProp2 U W propW
      (P.mapTotal2 j (P.canonicalTotal2 U V propV image))
      (P.canonicalTotal2 U W propW (P.composeImage j image)))

  canonicalSource2 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    composeNormalized (Target.const9 W {X = X}) (constEnv2 V) (constEnv2 U)
      (canonicalPair2 V W propW image) (restrictPair2 j)
    ≡ canonicalPair2 U W propW (P.restrictImage j image)
  canonicalSource2 {U = U} {V = V} j W propW image =
    makeSource2 j W (P.canonicalTotal2 V W propW image)
    ∙ cong (makePair2 U W) (P.totalProp2 U W propW
      (P.restrictTotal2 j (P.canonicalTotal2 V W propW image))
      (P.canonicalTotal2 U W propW (P.restrictImage j image)))
