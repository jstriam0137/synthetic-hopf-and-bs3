{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.Complex where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.S1 using (S¹; base; _·_)
open import Cubical.Homotopy.HSpace using (HSpace; S1-HSpace)
import Hopf.Comparisons.CircleOperations as Circle
import Hopf.Spheres.Complex as C

unitPole : C.T.e ≡ base
unitPole = refl

module Ordered = Circle.Comparison C.hspace S1-HSpace
module Reversed = Circle.Comparison (Circle.swap C.hspace) S1-HSpace

operation : (x y : S¹) → C.multiply x y ≡ x · y
operation = Ordered.multiply

clutchingOperation : (x y : S¹) → C.multiply y x ≡ x · y
clutchingOperation = Reversed.multiply
