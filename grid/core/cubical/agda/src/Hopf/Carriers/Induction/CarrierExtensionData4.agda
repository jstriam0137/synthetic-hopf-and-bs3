{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData4 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData3 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env3; at3; restrictEnv3; makeEnv3; localEnv3; constEnv3; makePair3; makeAmbient3; makeSource3; canonicalPair3)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram4; canonicalTotal4; mapTotal4; restrictTotal4; totalProp4; lowerProgram4; cellProgram4; totalProp3; canonicalTotal3)

  record Env4 (U : Region) : Type ℓ where
    constructor env4
    field
      lowerEnv4 : Env3 U
      pathEnv4 : (p : C) → rank p ≡ 3 → (u : Certificate U p) →
        restrictEnv3 (P.includeFaces u) lowerEnv4
        ≡ localEnv3 p (at3 lowerEnv4 p (u p (ident p)))
  open Env4 public

  at4 : {U : Region} → Env4 U → (p : C) → U p → Sec (T p)
  at4 e = at3 (lowerEnv4 e)

  restrictEnv4 : {U V : Region} → Include U V → Env4 V → Env4 U
  restrictEnv4 j e = env4 (restrictEnv3 j (lowerEnv4 e))
    (λ p r u → pathEnv4 e p r (P.mapCertificate j u))

  makeEnv4 : (U : Region) (V : Ambient) → P.TotalProgram4 U V → Sec V → Env4 U
  makeEnv4 U V pair s = env4
    (makeEnv3 U V (fst pair , P.lowerProgram4 (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv3 (Below p) V program s)
      (P.cellProgram4 (snd pair) p r u))

  localEnv4 : (p : C) → Sec (T p) → Env4 (Below p)
  localEnv4 p s = makeEnv4 (Below p) (T p)
    (P.canonicalTotal4 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv4 : (U : Region) → X → Env4 U
  constEnv4 U x = env4 (constEnv3 U x) (λ p r u → refl)

  makePair4 : (U : Region) (V : Ambient) → P.TotalProgram4 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv4 U)
  makePair4 U V pair = makeEnv4 U V pair , (λ x → refl)

  makeAmbient4 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram4 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv4 U) (makePair4 U V pair) ≡ makePair4 U W (P.mapTotal4 j pair)
  makeAmbient4 U j pair = refl

  restrictPair4 : {U V : Region} → Include U V →
    NormalizedMap (constEnv4 V) (constEnv4 U)
  restrictPair4 j = restrictEnv4 j , (λ x → refl)

  abstract
    makeSource4 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram4 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv4 V) (constEnv4 U)
        (makePair4 V W pair) (restrictPair4 j)
      ≡ makePair4 U W (P.restrictTotal4 j pair)
    makeSource4 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv4 j (fst (makePair4 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair4 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv4 U)
  canonicalPair4 U V propV image = makePair4 U V (P.canonicalTotal4 U V propV image)

  canonicalAmbient4 : (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv4 U) (canonicalPair4 U V propV image)
    ≡ canonicalPair4 U W propW (P.composeImage j image)
  canonicalAmbient4 U {V = V} {W = W} propV propW j image =
    cong (makePair4 U W) (P.totalProp4 U W propW
      (P.mapTotal4 j (P.canonicalTotal4 U V propV image))
      (P.canonicalTotal4 U W propW (P.composeImage j image)))

  canonicalSource4 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    composeNormalized (Target.const9 W {X = X}) (constEnv4 V) (constEnv4 U)
      (canonicalPair4 V W propW image) (restrictPair4 j)
    ≡ canonicalPair4 U W propW (P.restrictImage j image)
  canonicalSource4 {U = U} {V = V} j W propW image =
    makeSource4 j W (P.canonicalTotal4 V W propW image)
    ∙ cong (makePair4 U W) (P.totalProp4 U W propW
      (P.restrictTotal4 j (P.canonicalTotal4 V W propW image))
      (P.canonicalTotal4 U W propW (P.restrictImage j image)))

  abstract
    canonicalPrefix4 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv3 U))
        ((λ s → lowerEnv4 (fst (canonicalPair4 U V propV image) s)) ,
         (λ x → cong lowerEnv4 (snd (canonicalPair4 U V propV image) x)))
        (canonicalPair3 U V propV image)
    canonicalPrefix4 U V propV image =
      cong (makePair3 U V) (P.totalProp3 U V propV
        (image , P.lowerProgram4 (snd (P.canonicalTotal4 U V propV image)))
        (P.canonicalTotal3 U V propV image))
