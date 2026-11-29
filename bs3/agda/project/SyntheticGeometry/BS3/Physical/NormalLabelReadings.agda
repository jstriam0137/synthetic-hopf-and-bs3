{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.NormalLabelReadings where

-- Normal-label comparison takes place in the finite label set.  Its
-- image in the outer join retains the specified node path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; isSet⊎)
import SyntheticGeometry.BS3.Physical.AngularConeLabels as L
import SyntheticGeometry.BS3.Physical.EquatorialMeridianData as E
import SyntheticGeometry.BS3.Physical.ThreeRayCones as T
import SyntheticGeometry.BS3.Physical.OuterCone as O
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Labels; ray)

normal-node : {A Z : Type} (color : Labels Bool A Z) (b : Bool) (p : color ≡ inl b)
  → T.Coordinates.node color ∙ cong O.Coordinates.ray (cong T.Coordinates.tag p) ≡ cong ray p
normal-node color b p = sym (Square→compPath (λ i j → T.Coordinates.node (p i) j))
  ∙ sym (rUnit (cong ray p))

module Axial {A Z U : Type} (setA : isSet A) (setZ : isSet Z) (g : U → Z) where
  module Label = L.Axial {N = Bool} isSetBool setA setZ g using (code; label; view)
  module Rim = E.Rim {N = Bool} Label.view using (tag)
  LabelsSet = isSet⊎ isSetBool (isSet⊎ setA setZ)
  natural : (u : Bool ⊎ U) (b : Bool) (p : u ≡ inl b)
    {color : Labels Bool A Z} (q : color ≡ Label.code u)
    → Label.label u q ∙ cong Rim.tag p ≡ cong T.Coordinates.tag (q ∙ cong Label.code p)
  natural u b p {color} = J (λ u p → (q : color ≡ Label.code u)
      → Label.label u q ∙ cong Rim.tag (sym p)
        ≡ cong T.Coordinates.tag (q ∙ cong Label.code (sym p)))
    (λ q → sym (cong-∙ T.Coordinates.tag q refl)) (sym p)
  normal : (u : Bool ⊎ U) (b : Bool) (p : u ≡ inl b)
    {color : Labels Bool A Z} (q : color ≡ Label.code u) (n : color ≡ inl b)
    → Label.label u q ∙ cong Rim.tag p ≡ cong T.Coordinates.tag n
  normal u b p q n = natural u b p q
    ∙ cong (cong T.Coordinates.tag) (LabelsSet _ _ (q ∙ cong Label.code p) n)

module Diagonal {A Z : Type} (setA : isSet A) (setZ : isSet Z) where
  module Label = L.Diagonal {N = Bool} isSetBool setA setZ using (code; label)
  open import Cubical.HITs.Join using (join) renaming (inl to joinl)
  module Rim = E.Rim {N = Bool} {U = A} {Q = join A Z} joinl using (tag)
  LabelsSet = isSet⊎ isSetBool (isSet⊎ setA setZ)
  natural : (u : Bool ⊎ A) (b : Bool) (p : u ≡ inl b)
    {color : Labels Bool A Z} (q : color ≡ Label.code u)
    → Label.label u q ∙ cong Rim.tag p ≡ cong T.Coordinates.tag (q ∙ cong Label.code p)
  natural u b p {color} = J (λ u p → (q : color ≡ Label.code u)
      → Label.label u q ∙ cong Rim.tag (sym p)
        ≡ cong T.Coordinates.tag (q ∙ cong Label.code (sym p)))
    (λ q → sym (cong-∙ T.Coordinates.tag q refl)) (sym p)
  normal : (u : Bool ⊎ A) (b : Bool) (p : u ≡ inl b)
    {color : Labels Bool A Z} (q : color ≡ Label.code u) (n : color ≡ inl b)
    → Label.label u q ∙ cong Rim.tag p ≡ cong T.Coordinates.tag n
  normal u b p q n = natural u b p q
    ∙ cong (cong T.Coordinates.tag) (LabelsSet _ _ (q ∙ cong Label.code p) n)
