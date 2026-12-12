{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData10 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData10Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws10 as Laws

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
    using (makeAmbient10; restrictPair10; makeSource10; canonicalPair10;
      canonicalAmbient10; canonicalSource10; canonicalPrefix10;
      module CanonicalAmbient10; module CanonicalSource10)
  open Methods public hiding (canonicalPrefix10)

  abstract
    canonicalPrefix10 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv9 U))
        ((λ s → lowerEnv10 {U = U} (fst (canonicalPair10 U V propV image) s)) ,
         (λ x → cong (lowerEnv10 {U = U}) (snd (canonicalPair10 U V propV image) x)))
        (canonicalPair9 U V propV image)
    canonicalPrefix10 U V propV image = Methods.canonicalPrefix10 U V propV image
