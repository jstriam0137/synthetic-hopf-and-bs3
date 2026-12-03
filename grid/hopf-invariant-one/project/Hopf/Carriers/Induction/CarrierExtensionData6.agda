{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData6 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData6 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData5 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env5; at5; restrictEnv5; makeEnv5; localEnv5; constEnv5; makePair5; makeAmbient5; makeSource5; canonicalPair5)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram6; canonicalTotal6; mapTotal6; restrictTotal6; totalProp6; lowerProgram6; cellProgram6; totalProp5; canonicalTotal5)

  record Env6 (U : Region) : Type ℓ where
    constructor env6
    field
      lowerEnv6 : Env5 U
      pathEnv6 : (p : C) → rank p ≡ 5 → (u : Certificate U p) →
        restrictEnv5 (P.includeFaces u) lowerEnv6
        ≡ localEnv5 p (at5 lowerEnv6 p (u p (ident p)))
  open Env6 public

  at6 : {U : Region} → Env6 U → (p : C) → U p → Sec (T p)
  at6 e = at5 (lowerEnv6 e)

  restrictEnv6 : {U V : Region} → Include U V → Env6 V → Env6 U
  restrictEnv6 j e = env6 (restrictEnv5 j (lowerEnv6 e))
    (λ p r u → pathEnv6 e p r (P.mapCertificate j u))

  makeEnv6 : (U : Region) (V : Ambient) → P.TotalProgram6 U V → Sec V → Env6 U
  makeEnv6 U V pair s = env6
    (makeEnv5 U V (fst pair , P.lowerProgram6 (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv5 (Below p) V program s)
      (P.cellProgram6 (snd pair) p r u))

  localEnv6 : (p : C) → Sec (T p) → Env6 (Below p)
  localEnv6 p s = makeEnv6 (Below p) (T p)
    (P.canonicalTotal6 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv6 : (U : Region) → X → Env6 U
  constEnv6 U x = env6 (constEnv5 U x) (λ p r u → refl)

  makePair6 : (U : Region) (V : Ambient) → P.TotalProgram6 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv6 U)
  makePair6 U V pair = makeEnv6 U V pair , (λ x → refl)

  makeAmbient6 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram6 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv6 U) (makePair6 U V pair) ≡ makePair6 U W (P.mapTotal6 j pair)
  makeAmbient6 U j pair = refl

  restrictPair6 : {U V : Region} → Include U V →
    NormalizedMap (constEnv6 V) (constEnv6 U)
  restrictPair6 j = restrictEnv6 j , (λ x → refl)

  abstract
    makeSource6 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram6 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv6 V) (constEnv6 U)
        (makePair6 V W pair) (restrictPair6 j)
      ≡ makePair6 U W (P.restrictTotal6 j pair)
    makeSource6 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv6 j (fst (makePair6 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair6 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv6 U)
  canonicalPair6 U V propV image = makePair6 U V (P.canonicalTotal6 U V propV image)

  canonicalAmbient6 : (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv6 U) (canonicalPair6 U V propV image)
    ≡ canonicalPair6 U W propW (P.composeImage j image)
  canonicalAmbient6 U {V = V} {W = W} propV propW j image =
    cong (makePair6 U W) (P.totalProp6 U W propW
      (P.mapTotal6 j (P.canonicalTotal6 U V propV image))
      (P.canonicalTotal6 U W propW (P.composeImage j image)))

  canonicalSource6 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    composeNormalized (Target.const9 W {X = X}) (constEnv6 V) (constEnv6 U)
      (canonicalPair6 V W propW image) (restrictPair6 j)
    ≡ canonicalPair6 U W propW (P.restrictImage j image)
  canonicalSource6 {U = U} {V = V} j W propW image =
    makeSource6 j W (P.canonicalTotal6 V W propW image)
    ∙ cong (makePair6 U W) (P.totalProp6 U W propW
      (P.restrictTotal6 j (P.canonicalTotal6 V W propW image))
      (P.canonicalTotal6 U W propW (P.restrictImage j image)))

  abstract
    canonicalPrefix6 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv5 U))
        ((λ s → lowerEnv6 (fst (canonicalPair6 U V propV image) s)) ,
         (λ x → cong lowerEnv6 (snd (canonicalPair6 U V propV image) x)))
        (canonicalPair5 U V propV image)
    canonicalPrefix6 U V propV image =
      cong (makePair5 U V) (P.totalProp5 U V propV
        (image , P.lowerProgram6 (snd (P.canonicalTotal6 U V propV image)))
        (P.canonicalTotal5 U V propV image))
