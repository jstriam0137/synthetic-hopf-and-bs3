{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView6 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData6 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData6 as Environments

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
    using (Region; Certificate; Below; constEnv5; localEnv5; restrictEnv5; at5; constEnv6; env6; lowerEnv6; pathEnv6)
  open E
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (includeFaces)

  Data6 : ∀ {ℓS} {S : Type ℓS} → (X → S) → Region → Type (ℓ-max ℓ ℓS)
  Data6 unit U = Σ (NormalizedMap unit (constEnv5 U)) λ lower →
    (p : C) → rank p ≡ 5 → (u : Certificate U p) →
    Path (NormalizedMap unit (constEnv5 (Below p)))
      (postcomposeNormalized unit (constEnv5 U)
        (restrictEnv5 (P.includeFaces u)) lower)
      (postcomposeNormalized unit (constEnv5 U)
        (λ e → localEnv5 p (at5 e p (u p (ident p)))) lower)

  assemble6 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Data6 unit U → NormalizedMap unit (constEnv6 U)
  assemble6 unit U packet =
    (λ s → env6 (fst (fst packet) s)
      (λ p r u → cong (λ pair → fst pair s) (snd packet p r u))) ,
    (λ x i → env6 (snd (fst packet) x i)
      (λ p r u → normalizedComparisonSquare (snd packet p r u) x i))

  analyze6 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    NormalizedMap unit (constEnv6 U) → Data6 unit U
  analyze6 unit U pair =
    ((λ s → lowerEnv6 (fst pair s)) , (λ x → cong lowerEnv6 (snd pair x))) ,
    (λ p r u k → (λ s → pathEnv6 (fst pair s) p r u k) ,
      (λ x i → pathEnv6 (snd pair x i) p r u k))

  normalizedView6 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Iso (NormalizedMap unit (constEnv6 U)) (Data6 unit U)
  normalizedView6 unit U .Iso.fun = analyze6 unit U
  normalizedView6 unit U .Iso.inv = assemble6 unit U
  normalizedView6 unit U .Iso.sec pair = refl
  normalizedView6 unit U .Iso.ret pair = refl
