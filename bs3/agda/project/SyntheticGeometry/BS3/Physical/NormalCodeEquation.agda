{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.NormalCodeEquation where

-- The exact node equation for an arbitrary coded observer specializes
-- to a normal mark through its complete code reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (_⊎_; inl)
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Physical.OuterCone as O
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.SpokeWires as W
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as E

module Equation {U Q : Type} (view : U → Q)
  (x : Jn.join Bool U) (y : Jn.join Bool Q) (physical : Bool ⊎ Q)
  (comparison : y ≡ Jn.join→ (λ b → b) view x)
  (node : y ≡ O.Coordinates.ray physical) where
  module Rim = E.Rim {N = Bool} view using (F; tag; vertex)
  Property : (u : Bool ⊎ U) (b : Bool) → u ≡ inl b → Type
  Property u b p =
    (labels : physical ≡ Rim.tag u)
    (code : x ≡ Fan.Coordinates.ray u) (agrees : x ≡ O.Coordinates.ray u)
    (vertex : agrees ≡ code ∙ W.ray u)
    (equation : (comparison ∙ cong Rim.F agrees) ∙ Rim.vertex u ≡ node ∙ cong O.Coordinates.ray labels)
    → comparison ∙ cong Rim.F (code ∙ cong Fan.Coordinates.ray p)
      ≡ node ∙ cong O.Coordinates.ray (labels ∙ cong Rim.tag p)

  normal : (u : Bool ⊎ U) (b : Bool) (p : u ≡ inl b) → Property u b p
  normal u b p = J (λ u p → Property u b (sym p))
    (λ labels code agrees vertex equation →
      rUnit (comparison ∙ cong Rim.F (code ∙ refl))
      ∙ cong (λ h → (comparison ∙ cong Rim.F h) ∙ refl) (sym vertex)
      ∙ equation
      ∙ cong (node ∙_) (cong (cong O.Coordinates.ray) (rUnit labels))) (sym p)
