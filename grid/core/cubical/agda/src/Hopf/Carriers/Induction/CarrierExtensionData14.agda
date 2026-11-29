{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData14 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData14Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws14 as Laws
import Hopf.Carriers.Induction.CarrierExtensionDataPrefixPair14 as Prefixes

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

  module Base = Core.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
  open Base public
  module Methods = Laws.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
    using (makeAmbient14; restrictPair14; makeSource14; canonicalPair14;
      canonicalAmbient14; canonicalSource14; canonicalPrefix14;
      module CanonicalAmbient14; module CanonicalSource14)
  open Methods public hiding (canonicalPrefix14)

  module Pref = Prefixes.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Prefix14)

  abstract
    canonicalPrefix14 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv13 U))
        ((λ s → lowerEnv14 {U = U} (fst (canonicalPair14 U V propV image) s)) ,
         (λ x → cong (lowerEnv14 {U = U}) (snd (canonicalPair14 U V propV image) x)))
        (canonicalPair13 U V propV image)
    canonicalPrefix14 U V propV image =
      Pref.Prefix14.comparison U V (P.canonicalTotal14 U V propV image)
      ∙ Methods.canonicalPrefix14 U V propV image
