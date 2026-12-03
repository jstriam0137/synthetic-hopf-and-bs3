{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierExtensionData7 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData7 as Programs
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.NeutralPathExport as Paths

import Hopf.Carriers.Induction.CarrierExtensionData6 as PreviousEnvironments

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

  module Previous = PreviousEnvironments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X using (Region; Ambient; Image; Include; Inc; Certificate; Below; Sec; module Target; Env6; at6; restrictEnv6; makeEnv6; localEnv6; constEnv6; makePair6; makeAmbient6; makeSource6; canonicalPair6)
  open Previous public
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (Region; Ambient; Certificate; Below; Include; Inc; Image; includeFaces; mapCertificate; restrictImage; composeImage; directImage; cellInclusion; insideImage; imageProp; TotalProgram7; canonicalTotal7; mapTotal7; restrictTotal7; totalProp7; lowerProgram7; cellProgram7; totalProp6; canonicalTotal6)

  EnvironmentLayer7 : (U : Region) → Env6 U → Type ℓ
  EnvironmentLayer7 U lower = (p : C) → rank p ≡ 6 → (u : Certificate U p) →
    restrictEnv6 (P.includeFaces u) lower
    ≡ localEnv6 p (at6 lower p (u p (ident p)))

  Env7 : Region → Type ℓ
  Env7 U = Σ (Env6 U) (EnvironmentLayer7 U)
  env7 : {U : Region} (lower : Env6 U) → EnvironmentLayer7 U lower → Env7 U
  env7 lower cells = lower , cells
  lowerEnv7 : {U : Region} → Env7 U → Env6 U
  lowerEnv7 = fst
  pathEnv7 : {U : Region} (environment : Env7 U) →
    EnvironmentLayer7 U (lowerEnv7 environment)
  pathEnv7 = snd

  at7 : {U : Region} → Env7 U → (p : C) → U p → Sec (T p)
  at7 {U = U} e = at6 {U = U} (lowerEnv7 {U = U} e)

  restrictEnv7 : {U V : Region} → Include U V → Env7 V → Env7 U
  restrictEnv7 {U = U} {V = V} j e = env7 {U = U}
    (restrictEnv6 {U = U} {V = V} j (lowerEnv7 {U = V} e))
    (λ p r u → pathEnv7 {U = V} e p r (P.mapCertificate {U = U} {V = V} j u))

  makeEnv7 : (U : Region) (V : Ambient) → P.TotalProgram7 U V → Sec V → Env7 U
  makeEnv7 U V pair s = env7 {U = U}
    (makeEnv6 U V (fst pair , P.lowerProgram7 {U = U} {V = V} {image = fst pair} (snd pair)) s)
    (λ p r u → cong (λ program → makeEnv6 (Below p) V program s)
      (P.cellProgram7 {U = U} {V = V} {image = fst pair} (snd pair) p r u))

  localEnv7 : (p : C) → Sec (T p) → Env7 (Below p)
  localEnv7 p s = makeEnv7 (Below p) (T p)
    (P.canonicalTotal7 (Below p) (T p) (propT p) (P.insideImage p)) s

  constEnv7 : (U : Region) → X → Env7 U
  constEnv7 U x = env7 {U = U} (constEnv6 U x) (λ p r u → refl)

  makePair7 : (U : Region) (V : Ambient) → P.TotalProgram7 U V →
    NormalizedMap (Target.const9 V {X = X}) (constEnv7 U)
  makePair7 U V pair = makeEnv7 U V pair , (λ x → refl)

  makeAmbient7 : (U : Region) {V W : Ambient} (j : Inc V W) (pair : P.TotalProgram7 U V) →
    strictPrecomposeNormalized (Target.const9 W {X = X}) (Target.res9 {U = V} {V = W} j {X = X})
      (constEnv7 U) (makePair7 U V pair) ≡ makePair7 U W (P.mapTotal7 {U = U} {V = V} {W = W} j pair)
  makeAmbient7 U {V = V} {W = W} j pair = refl

  restrictPair7 : {U V : Region} → Include U V →
    NormalizedMap (constEnv7 V) (constEnv7 U)
  restrictPair7 {U = U} {V = V} j = restrictEnv7 {U = U} {V = V} j , (λ x → refl)

  abstract
    makeSource7 : {U V : Region} (j : Include U V) (W : Ambient)
      (pair : P.TotalProgram7 V W) →
      composeNormalized (Target.const9 W {X = X}) (constEnv7 V) (constEnv7 U)
        (makePair7 V W pair) (restrictPair7 {U = U} {V = V} j)
      ≡ makePair7 U W (P.restrictTotal7 {U = U} {V = V} {W = W} j pair)
    makeSource7 {U = U} {V = V} j W pair i =
      (λ s → restrictEnv7 {U = U} {V = V} j (fst (makePair7 V W pair) s)) ,
      (λ x → sym (lUnit refl) i)

  canonicalPair7 : (U : Region) (V : Ambient) (propV : (d : D) → isProp (V d))
    → Image U V → NormalizedMap (Target.const9 V {X = X}) (constEnv7 U)
  canonicalPair7 U V propV image = makePair7 U V (P.canonicalTotal7 U V propV image)

  module CanonicalAmbient7 (U : Region) {V W : Ambient}
    (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
    (j : Inc V W) (image : Image U V) = Paths.Congruence
      {A = P.TotalProgram7 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv7 U)}
      (makePair7 U W)
      (P.mapTotal7 {U = U} {V = V} {W = W} j (P.canonicalTotal7 U V propV image))
      (P.canonicalTotal7 U W propW (P.composeImage {U = U} {V = V} {W = W} j image))
      (P.totalProp7 U W propW _ _)
  open CanonicalAmbient7 public using () renaming (comparison to canonicalAmbient7)

  module CanonicalSource7 {U V : Region} (j : Include U V) (W : Ambient)
    (propW : (d : D) → isProp (W d)) (image : Image V W) =
    Paths.Through
      {A = P.TotalProgram7 U W}
      {B = NormalizedMap (Target.const9 W {X = X}) (constEnv7 U)}
      (makePair7 U W)
      (P.restrictTotal7 {U = U} {V = V} {W = W} j (P.canonicalTotal7 V W propW image))
      (P.canonicalTotal7 U W propW (P.restrictImage {U = U} {V = V} {W = W} j image))
      (composeNormalized (Target.const9 W {X = X}) (constEnv7 V) (constEnv7 U)
        (canonicalPair7 V W propW image) (restrictPair7 {U = U} {V = V} j))
      (makeSource7 {U = U} {V = V} j W (P.canonicalTotal7 V W propW image))
      (P.totalProp7 U W propW _ _)
  open CanonicalSource7 public using () renaming (comparison to canonicalSource7)

  abstract
    canonicalPrefix7 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv6 U))
        ((λ s → lowerEnv7 {U = U} (fst (canonicalPair7 U V propV image) s)) ,
         (λ x → cong (lowerEnv7 {U = U}) (snd (canonicalPair7 U V propV image) x)))
        (canonicalPair6 U V propV image)
    canonicalPrefix7 U V propV image =
      cong (makePair6 U V) (P.totalProp6 U V propV
        (image , P.lowerProgram7 {U = U} {V = V} {image = image} (snd (P.canonicalTotal7 U V propV image)))
        (P.canonicalTotal6 U V propV image))
