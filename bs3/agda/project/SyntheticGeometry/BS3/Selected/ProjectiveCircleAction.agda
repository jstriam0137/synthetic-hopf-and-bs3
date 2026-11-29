{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectiveCircleAction where

-- The original two directed square semicircles give the circle action.
-- The multiplication law is the connected wedge extension with its
-- actual unit-corner path, for the same selected circle multiplication.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Homotopy.WedgeConnectivity
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as Square

direction : Real → Bool
direction S.north = true
direction S.south = false

module Construction (T : TwoPointSets) where
  open Square.Construction T public using (half; sweep)
  Q = Square.Square T

  rotate : C → Q → Q
  rotate S.north z = z
  rotate S.south z = half z
  rotate (S.merid a i) z = sweep (direction a) z (~ i)

  unit : (z : Q) → rotate C-point z ≡ z
  unit z = refl
  half-turn : (z : Q) → rotate S.south z ≡ half z
  half-turn z = refl

  module Product (z : Q) where
    right : (a : C) → rotate (multiply a C-point) z ≡ rotate a (rotate C-point z)
    right a = cong (λ c → rotate c z) (unit-right a)
    left : (b : C) → rotate (multiply C-point b) z ≡ rotate C-point (rotate b z)
    left b = cong (λ c → rotate c z) (unit-left b)
    corner : right C-point ≡ left C-point
    corner = cong (cong (λ c → rotate c z)) (sym (lUnit (unit-left C-point)))
    module W = WedgeConnectivity 1 1 (C , C-point) C-connected (C , C-point) C-connected
      (λ a b → (rotate (multiply a b) z ≡ rotate a (rotate b z)) , Square.groupoid-square T _ _)
      right left corner using (extension; left; right; hom)

  multiply-action : (a b : C) (z : Q) → rotate (multiply a b) z ≡ rotate a (rotate b z)
  multiply-action a b z = Product.W.extension z a b
