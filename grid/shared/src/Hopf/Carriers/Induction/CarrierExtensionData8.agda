{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData8 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData8Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws8 as Laws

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
    using (makeAmbient8; restrictPair8; makeSource8; canonicalPair8;
      canonicalAmbient8; canonicalSource8; canonicalPrefix8;
      module CanonicalAmbient8; module CanonicalSource8)
  open Methods public hiding (canonicalPrefix8)

  abstract
    canonicalPrefix8 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv7 U))
        ((λ s → lowerEnv8 {U = U} (fst (canonicalPair8 U V propV image) s)) ,
         (λ x → cong (lowerEnv8 {U = U}) (snd (canonicalPair8 U V propV image) x)))
        (canonicalPair7 U V propV image)
    canonicalPrefix8 U V propV image = Methods.canonicalPrefix8 U V propV image
