{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView3 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData3 as Environments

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
  open E

  Data3 : ∀ {ℓS} {S : Type ℓS} → (X → S) → Region → Type (ℓ-max ℓ ℓS)
  Data3 unit U = Σ (NormalizedMap unit (constEnv2 U)) λ lower →
    (p : C) → rank p ≡ 2 → (u : Certificate U p) →
    Path (NormalizedMap unit (constEnv2 (Below p)))
      (postcomposeNormalized unit (constEnv2 U)
        (restrictEnv2 (P.includeFaces u)) lower)
      (postcomposeNormalized unit (constEnv2 U)
        (λ e → localEnv2 p (at2 e p (u p (ident p)))) lower)

  assemble3 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Data3 unit U → NormalizedMap unit (constEnv3 U)
  assemble3 unit U packet =
    (λ s → env3 (fst (fst packet) s)
      (λ p r u → cong (λ pair → fst pair s) (snd packet p r u))) ,
    (λ x i → env3 (snd (fst packet) x i)
      (λ p r u → normalizedComparisonSquare (snd packet p r u) x i))

  analyze3 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    NormalizedMap unit (constEnv3 U) → Data3 unit U
  analyze3 unit U pair =
    ((λ s → lowerEnv3 (fst pair s)) , (λ x → cong lowerEnv3 (snd pair x))) ,
    (λ p r u k → (λ s → pathEnv3 (fst pair s) p r u k) ,
      (λ x i → pathEnv3 (snd pair x i) p r u k))

  normalizedView3 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Iso (NormalizedMap unit (constEnv3 U)) (Data3 unit U)
  normalizedView3 unit U .Iso.fun = analyze3 unit U
  normalizedView3 unit U .Iso.inv = assemble3 unit U
  normalizedView3 unit U .Iso.sec pair = refl
  normalizedView3 unit U .Iso.ret pair = refl
