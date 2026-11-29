{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData3 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData2 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env2; at2; restrictEnv2; makeEnv2; localEnv2; constEnv2; makePair2; makeAmbient2; makeSource2; canonicalPair2)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram3; canonicalTotal3; mapTotal3; restrictTotal3; totalProp3; lowerProgram3; cellProgram3; totalProp2; canonicalTotal2)

  record Env3 (U : Region) : Type ℓ where
    constructor env3
    field
      lowerEnv3 : Env2 U
      pathEnv3 : (p : C) → rank p ≡ 2 → (u : Certificate U p) →
        restrictEnv2 (P.includeFaces u) lowerEnv3
        ≡ localEnv2 p (at2 lowerEnv3 p (u p (ident p)))
  open Env3 public

  at3 : {U : Region} → Env3 U → (p : C) → U p → Sec (T p)
  at3 e = at2 (lowerEnv3 e)

  restrictEnv3 : {U V : Region} → Include U V → Env3 V → Env3 U
  restrictEnv3 j e = env3 (restrictEnv2 j (lowerEnv3 e))
    (λ p r u → pathEnv3 e p r (P.mapCertificate j u))

  makeEnv3 : (U : Region) (V : Ambient) → P.TotalProgram3 U V → Sec V → Env3 U
  makeEnv3 U V pair s = env3
    (makeEnv2 U V (fst pair , P.lowerProgram3 (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv2 (Below p) V program s)
      (P.cellProgram3 (snd pair) p r u))

  localEnv3 : (p : C) → Sec (T p) → Env3 (Below p)
  localEnv3 p s = makeEnv3 (Below p) (T p)
    (P.canonicalTotal3 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv3 : (U : Region) → X → Env3 U
  constEnv3 U x = env3 (constEnv2 U x) (λ p r u → refl)

  makePair3 : (U : Region) (V : Ambient) → P.TotalProgram3 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv3 U)
  makePair3 U V pair = makeEnv3 U V pair , (λ x → refl)

  makeAmbient3 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram3 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv3 U) (makePair3 U V pair) ≡ makePair3 U W (P.mapTotal3 j pair)
  makeAmbient3 U j pair = refl

  restrictPair3 : {U V : Region} → Include U V →
    NormalizedMap (constEnv3 V) (constEnv3 U)
  restrictPair3 j = restrictEnv3 j , (λ x → refl)

  abstract
    makeSource3 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram3 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv3 V) (constEnv3 U)
        (makePair3 V W pair) (restrictPair3 j)
      ≡ makePair3 U W (P.restrictTotal3 j pair)
    makeSource3 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv3 j (fst (makePair3 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair3 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv3 U)
  canonicalPair3 U V propV image = makePair3 U V (P.canonicalTotal3 U V propV image)

  canonicalAmbient3 : (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv3 U) (canonicalPair3 U V propV image)
    ≡ canonicalPair3 U W propW (P.composeImage j image)
  canonicalAmbient3 U {V = V} {W = W} propV propW j image =
    cong (makePair3 U W) (P.totalProp3 U W propW
      (P.mapTotal3 j (P.canonicalTotal3 U V propV image))
      (P.canonicalTotal3 U W propW (P.composeImage j image)))

  canonicalSource3 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    composeNormalized (Target.const9 W {X = X}) (constEnv3 V) (constEnv3 U)
      (canonicalPair3 V W propW image) (restrictPair3 j)
    ≡ canonicalPair3 U W propW (P.restrictImage j image)
  canonicalSource3 {U = U} {V = V} j W propW image =
    makeSource3 j W (P.canonicalTotal3 V W propW image)
    ∙ cong (makePair3 U W) (P.totalProp3 U W propW
      (P.restrictTotal3 j (P.canonicalTotal3 V W propW image))
      (P.canonicalTotal3 U W propW (P.restrictImage j image)))

  abstract
    canonicalPrefix3 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv2 U))
        ((λ s → lowerEnv3 (fst (canonicalPair3 U V propV image) s)) ,
         (λ x → cong lowerEnv3 (snd (canonicalPair3 U V propV image) x)))
        (canonicalPair2 U V propV image)
    canonicalPrefix3 U V propV image =
      cong (makePair2 U V) (P.totalProp2 U V propV
        (image , P.lowerProgram3 (snd (P.canonicalTotal3 U V propV image)))
        (P.canonicalTotal2 U V propV image))
