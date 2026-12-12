{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView5 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData5 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData5 as Environments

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
    using (Region; Certificate; Below; constEnv4; localEnv4; restrictEnv4; at4; constEnv5; env5; lowerEnv5; pathEnv5)
  open E
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (includeFaces)

  Data5 : ∀ {ℓS} {S : Type ℓS} → (X → S) → Region → Type (ℓ-max ℓ ℓS)
  Data5 unit U = Σ (NormalizedMap unit (constEnv4 U)) λ lower →
    (p : C) → rank p ≡ 4 → (u : Certificate U p) →
    Path (NormalizedMap unit (constEnv4 (Below p)))
      (postcomposeNormalized unit (constEnv4 U)
        (restrictEnv4 (P.includeFaces u)) lower)
      (postcomposeNormalized unit (constEnv4 U)
        (λ e → localEnv4 p (at4 e p (u p (ident p)))) lower)

  assemble5 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Data5 unit U → NormalizedMap unit (constEnv5 U)
  assemble5 unit U packet =
    (λ s → env5 (fst (fst packet) s)
      (λ p r u → cong (λ pair → fst pair s) (snd packet p r u))) ,
    (λ x i → env5 (snd (fst packet) x i)
      (λ p r u → normalizedComparisonSquare (snd packet p r u) x i))

  analyze5 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    NormalizedMap unit (constEnv5 U) → Data5 unit U
  analyze5 unit U pair =
    ((λ s → lowerEnv5 (fst pair s)) , (λ x → cong lowerEnv5 (snd pair x))) ,
    (λ p r u k → (λ s → pathEnv5 (fst pair s) p r u k) ,
      (λ x i → pathEnv5 (snd pair x i) p r u k))

  normalizedView5 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Iso (NormalizedMap unit (constEnv5 U)) (Data5 unit U)
  normalizedView5 unit U .Iso.fun = analyze5 unit U
  normalizedView5 unit U .Iso.inv = assemble5 unit U
  normalizedView5 unit U .Iso.sec pair = refl
  normalizedView5 unit U .Iso.ret pair = refl
