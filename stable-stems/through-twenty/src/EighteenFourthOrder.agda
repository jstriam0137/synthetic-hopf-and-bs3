{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthOrder where

-- The truncated charts require just the upper bound on S⁵.
-- The corresponding lower families are unconditional.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import EighteenSixExact using (A₅; c₅)
open import EighteenThirdLift using (module Bit)
open import KleinByKlein using (Model)
open import EighteenFourthLine public using (four; Whole; module Four)
import EighteenFourthLine as L
import EighteenFourthKernel as K

abstract
  five : Lower {A₅} 32 c₅
  five = K.ascent four

  third : Upper {A₅} 32 c₅ → T.∥ GroupEquiv Model Bit.group ∥₁
  third u = L.third (K.three u)

  fourth : Upper {A₅} 32 c₅ → T.∥ GroupEquiv Whole Four.group ∥₁
  fourth u = L.fourth (K.upper u)
