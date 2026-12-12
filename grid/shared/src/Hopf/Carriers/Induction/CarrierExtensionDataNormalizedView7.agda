{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView7 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData7 as Programs
import Hopf.Cochains.BoundedCochains as Core

import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataLocalIdentity6 as Identities
import Hopf.Foundations.NormalizedIdentityPostcomposition as Post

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
    using (Region; Certificate; Below; constEnv6; localEnv6; restrictEnv6; at6; constEnv7; env7; lowerEnv7; pathEnv7)
  open E
  module P = Programs.Construction C D pr le weak rank ident T propT inside using (includeFaces)
  module Ids = Identities.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
    using (localUnitIdentity; restrictUnitIdentity)

  Data7 : ∀ {ℓS} {S : Type ℓS} → (X → S) → Region → Type (ℓ-max ℓ ℓS)
  Data7 unit U = Σ (NormalizedMap unit (constEnv6 U)) λ lower →
    (p : C) → rank p ≡ 6 → (u : Certificate U p) →
    Path (NormalizedMap unit (constEnv6 (Below p)))
      (Post.Construction.result unit (constEnv6 U) (constEnv6 (Below p))
        (restrictEnv6 {U = Below p} {V = U} (P.includeFaces u))
        (Ids.restrictUnitIdentity {U = Below p} {V = U} (P.includeFaces u)) lower)
      (Post.Construction.result unit (constEnv6 U) (constEnv6 (Below p))
        (λ e → localEnv6 p (at6 e p (u p (ident p))))
        (Ids.localUnitIdentity p) lower)

  assemble7 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Data7 unit U → NormalizedMap unit (constEnv7 U)
  assemble7 unit U packet =
    (λ s → env7 (fst (fst packet) s)
      (λ p r u → cong (λ pair → fst pair s) (snd packet p r u))) ,
    (λ x i → env7 (snd (fst packet) x i)
      (λ p r u → normalizedComparisonSquare (snd packet p r u) x i))

  analyze7 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    NormalizedMap unit (constEnv7 U) → Data7 unit U
  analyze7 unit U pair =
    ((λ s → lowerEnv7 (fst pair s)) , (λ x → cong lowerEnv7 (snd pair x))) ,
    (λ p r u k → (λ s → pathEnv7 (fst pair s) p r u k) ,
      (λ x i → pathEnv7 (snd pair x i) p r u k))

  normalizedView7 : ∀ {ℓS} {S : Type ℓS} (unit : X → S) (U : Region) →
    Iso (NormalizedMap unit (constEnv7 U)) (Data7 unit U)
  normalizedView7 unit U .Iso.fun = analyze7 unit U
  normalizedView7 unit U .Iso.inv = assemble7 unit U
  normalizedView7 unit U .Iso.sec pair = refl
  normalizedView7 unit U .Iso.ret pair = refl
