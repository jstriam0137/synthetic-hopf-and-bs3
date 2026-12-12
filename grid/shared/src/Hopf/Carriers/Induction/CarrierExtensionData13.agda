{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData13 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData13Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws13 as Laws
import Hopf.Carriers.Induction.CarrierExtensionDataPrefixPair13 as Prefixes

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
    using (makeAmbient13; restrictPair13; makeSource13; canonicalPair13;
      canonicalAmbient13; canonicalSource13; canonicalPrefix13;
      module CanonicalAmbient13; module CanonicalSource13)
  open Methods public hiding (canonicalPrefix13)

  module Pref = Prefixes.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Prefix13)

  abstract
    canonicalPrefix13 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv12 U))
        ((λ s → lowerEnv13 {U = U} (fst (canonicalPair13 U V propV image) s)) ,
         (λ x → cong (lowerEnv13 {U = U}) (snd (canonicalPair13 U V propV image) x)))
        (canonicalPair12 U V propV image)
    canonicalPrefix13 U V propV image =
      Pref.Prefix13.comparison U V (P.canonicalTotal13 U V propV image)
      ∙ Methods.canonicalPrefix13 U V propV image
