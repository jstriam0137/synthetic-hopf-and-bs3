{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData15 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData15Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws15 as Laws
import Hopf.Carriers.Induction.CarrierExtensionDataPrefixPair15 as Prefixes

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
    using (makeAmbient15; restrictPair15; makeSource15; canonicalPair15;
      canonicalAmbient15; canonicalSource15; canonicalPrefix15;
      module CanonicalAmbient15; module CanonicalSource15)
  open Methods public hiding (canonicalPrefix15)

  module Pref = Prefixes.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (module Prefix15)

  abstract
    canonicalPrefix15 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv14 U))
        ((λ s → lowerEnv15 {U = U} (fst (canonicalPair15 U V propV image) s)) ,
         (λ x → cong (lowerEnv15 {U = U}) (snd (canonicalPair15 U V propV image) x)))
        (canonicalPair14 U V propV image)
    canonicalPrefix15 U V propV image =
      Pref.Prefix15.comparison U V (P.canonicalTotal15 U V propV image)
      ∙ Methods.canonicalPrefix15 U V propV image
