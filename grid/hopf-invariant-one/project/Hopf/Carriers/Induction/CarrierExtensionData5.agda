{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData5 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData5 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData4 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env4; at4; restrictEnv4; makeEnv4; localEnv4; constEnv4; makePair4; makeAmbient4; makeSource4; canonicalPair4)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram5; canonicalTotal5; mapTotal5; restrictTotal5; totalProp5; lowerProgram5; cellProgram5; totalProp4; canonicalTotal4)

  record Env5 (U : Region) : Type ℓ where
    constructor env5
    field
      lowerEnv5 : Env4 U
      pathEnv5 : (p : C) → rank p ≡ 4 → (u : Certificate U p) →
        restrictEnv4 (P.includeFaces u) lowerEnv5
        ≡ localEnv4 p (at4 lowerEnv5 p (u p (ident p)))
  open Env5 public

  at5 : {U : Region} → Env5 U → (p : C) → U p → Sec (T p)
  at5 e = at4 (lowerEnv5 e)

  restrictEnv5 : {U V : Region} → Include U V → Env5 V → Env5 U
  restrictEnv5 j e = env5 (restrictEnv4 j (lowerEnv5 e))
    (λ p r u → pathEnv5 e p r (P.mapCertificate j u))

  makeEnv5 : (U : Region) (V : Ambient) → P.TotalProgram5 U V → Sec V → Env5 U
  makeEnv5 U V pair s = env5
    (makeEnv4 U V (fst pair , P.lowerProgram5 (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv4 (Below p) V program s)
      (P.cellProgram5 (snd pair) p r u))

  localEnv5 : (p : C) → Sec (T p) → Env5 (Below p)
  localEnv5 p s = makeEnv5 (Below p) (T p)
    (P.canonicalTotal5 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv5 : (U : Region) → X → Env5 U
  constEnv5 U x = env5 (constEnv4 U x) (λ p r u → refl)

  makePair5 : (U : Region) (V : Ambient) → P.TotalProgram5 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv5 U)
  makePair5 U V pair = makeEnv5 U V pair , (λ x → refl)

  makeAmbient5 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram5 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv5 U) (makePair5 U V pair) ≡ makePair5 U W (P.mapTotal5 j pair)
  makeAmbient5 U j pair = refl

  restrictPair5 : {U V : Region} → Include U V →
    NormalizedMap (constEnv5 V) (constEnv5 U)
  restrictPair5 j = restrictEnv5 j , (λ x → refl)

  abstract
    makeSource5 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram5 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv5 V) (constEnv5 U)
        (makePair5 V W pair) (restrictPair5 j)
      ≡ makePair5 U W (P.restrictTotal5 j pair)
    makeSource5 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv5 j (fst (makePair5 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair5 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv5 U)
  canonicalPair5 U V propV image = makePair5 U V (P.canonicalTotal5 U V propV image)

  canonicalAmbient5 : (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 j {X = X})
      (constEnv5 U) (canonicalPair5 U V propV image)
    ≡ canonicalPair5 U W propW (P.composeImage j image)
  canonicalAmbient5 U {V = V} {W = W} propV propW j image =
    cong (makePair5 U W) (P.totalProp5 U W propW
      (P.mapTotal5 j (P.canonicalTotal5 U V propV image))
      (P.canonicalTotal5 U W propW (P.composeImage j image)))

  canonicalSource5 : {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) →
    composeNormalized (Target.const9 W {X = X}) (constEnv5 V) (constEnv5 U)
      (canonicalPair5 V W propW image) (restrictPair5 j)
    ≡ canonicalPair5 U W propW (P.restrictImage j image)
  canonicalSource5 {U = U} {V = V} j W propW image =
    makeSource5 j W (P.canonicalTotal5 V W propW image)
    ∙ cong (makePair5 U W) (P.totalProp5 U W propW
      (P.restrictTotal5 j (P.canonicalTotal5 V W propW image))
      (P.canonicalTotal5 U W propW (P.restrictImage j image)))

  abstract
    canonicalPrefix5 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv4 U))
        ((λ s → lowerEnv5 (fst (canonicalPair5 U V propV image) s)) ,
         (λ x → cong lowerEnv5 (snd (canonicalPair5 U V propV image) x)))
        (canonicalPair4 U V propV image)
    canonicalPrefix5 U V propV image =
      cong (makePair4 U V) (P.totalProp4 U V propV
        (image , P.lowerProgram5 (snd (P.canonicalTotal5 U V propV image)))
        (P.canonicalTotal4 U V propV image))
