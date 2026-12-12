{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierExtensionData9 where

-- Transparent public facade over independently checked core and laws.
-- All environment fields remain ordinary relevant sections and paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.Induction.CarrierExtensionData9Constants as Core
import Hopf.Carriers.Induction.CarrierExtensionDataLaws9 as Laws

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
    using (makeAmbient9; restrictPair9; makeSource9; canonicalPair9;
      canonicalAmbient9; canonicalSource9; canonicalPrefix9;
      module CanonicalAmbient9; module CanonicalSource9)
  open Methods public hiding (canonicalPrefix9)

  abstract
    canonicalPrefix9 : (U : Region) (V : Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      Path (NormalizedMap (Target.const9 V {X = X}) (constEnv8 U))
        ((λ s → lowerEnv9 {U = U} (fst (canonicalPair9 U V propV image) s)) ,
         (λ x → cong (lowerEnv9 {U = U}) (snd (canonicalPair9 U V propV image) x)))
        (canonicalPair8 U V propV image)
    canonicalPrefix9 U V propV image = Methods.canonicalPrefix9 U V propV image
