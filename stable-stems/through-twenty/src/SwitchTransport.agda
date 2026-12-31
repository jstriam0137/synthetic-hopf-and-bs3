{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SwitchTransport where

-- Normalize two observations of an action together, using its unit.
-- Where the parameter vanishes the comparison paths of both
-- observations lift to the same path in the acted-on space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Data.Sigma using (_×_)

module On {Y K A Z : Type} (at : K)
  (observe : Y → A) (z : Y → Z) (y : Y) (move : K → Y)
  (unit : move at ≡ y) (low : (k : K) → observe (move k) ≡ observe (move at))
  (high : (k : K) → z (move k) ≡ z (move at)) where
  private
    module Adjust {V : Type} (f : Y → V) (path : (k : K) → f (move k) ≡ f (move at)) where
      route : (k : K) → f y ≡ f (move k)
      route k = cong f (sym unit) ∙ (path at ∙ sym (path k))
      abstract
        same : cong f (sym unit) ≡ route at
        same = rUnit (cong f (sym unit)) ∙ cong (cong f (sym unit) ∙_) (sym (rCancel (path at)))
  open Adjust observe low public using () renaming (route to view)
  open Adjust z high public using () renaming (route to row)
  Witness : K → Type
  Witness k = Σ[ p ∈ y ≡ move k ] (cong observe p ≡ view k) × (cong z p ≡ row k)
  abstract
    lift-at : (k : K) → k ≡ at → Witness k
    lift-at k u = subst Witness (sym u)
      (sym unit , Adjust.same observe low , Adjust.same z high)
