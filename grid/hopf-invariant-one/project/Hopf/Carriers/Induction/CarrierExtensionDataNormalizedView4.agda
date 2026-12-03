{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView4 where

-- An environment contains actual carrier sections and actual paths among
-- their restrictions. It is not asserted to be a proposition.  Only the
-- combinatorial programs used to construct it have the hProp property.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare using (normalizedComparisonSquare)
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments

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

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
    using (Region; Certificate; Below; constEnv3; localEnv3; restrictEnv3; at3; constEnv4; env4; lowerEnv4; pathEnv4)
  open E
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (includeFaces)

  Data4 : ∀ {ℓS} {S : Type ℓS} → (X → S) → Region → Type (ℓ-max ℓ ℓS)
  Data4 unit U = Σ (NormalizedMap unit (constEnv3 U)) λ lower →
    (p : C) → rank p ≡ 3 → (u : Certificate U p) →
    Path (NormalizedMap unit (constEnv3 (Below p)))
      (postcomposeNormalized unit (constEnv3 U)
        (restrictEnv3 (P.includeFaces u)) lower)
      (postcomposeNormalized unit (constEnv3 U)
        (λ e → localEnv3 p (at3 e p (u p (ident p)))) lower)

  assemble4 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Data4 unit U → NormalizedMap unit (constEnv4 U)
  assemble4 unit U packet =
    (λ s → env4 (fst (fst packet) s)
      (λ p r u → cong (λ pair → fst pair s) (snd packet p r u))) ,
    (λ x i → env4 (snd (fst packet) x i)
      (λ p r u → normalizedComparisonSquare (snd packet p r u) x i))

  analyze4 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    NormalizedMap unit (constEnv4 U) → Data4 unit U
  analyze4 unit U pair =
    ((λ s → lowerEnv4 (fst pair s)) , (λ x → cong lowerEnv4 (snd pair x))) ,
    (λ p r u k → (λ s → pathEnv4 (fst pair s) p r u k) ,
      (λ x i → pathEnv4 (snd pair x i) p r u k))

  normalizedView4 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Iso (NormalizedMap unit (constEnv4 U)) (Data4 unit U)
  normalizedView4 unit U .Iso.fun = analyze4 unit U
  normalizedView4 unit U .Iso.inv = assemble4 unit U
  normalizedView4 unit U .Iso.sec pair = refl
  normalizedView4 unit U .Iso.ret pair = refl
