{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyRimBound where

-- The two Whitehead columns between S¹³ and S¹⁵ in stem twenty.

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import MarkedSeventh using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import OddSphereFiniteness using (module Odd)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import TwentyRimTransfer public using (A; c; E₁₃; E₁₄; H₁₄; P₁₃; P₁₄)
import TwentyRimTransfer
import TwentyStableImage
import NineteenUpperSizes

module B = TwentyRimTransfer.At seventh-stem (eighth-stem 15) NineteenUpperSizes.period
  (Odd.bounded 5 19) (isFinSet→Discrete (Odd.finite 5 19))

abstract
  fourteen : Upper {A 14} 128 (c 14)
  fourteen = B.fourteen TwentyStableImage.fifteen

  thirteen : Upper {A 13} 64 (c 13)
  thirteen = B.thirteen fourteen

  fifteen-low : Lower {A 14} 128 (c 14) → Lower {A 15} 8 (c 15)
  fifteen-low = TwentyRimTransfer.K₁₄.via (c 15) 16 8 B.kernel₁₄
    (isFinSet→Discrete (Odd.finite 6 19))
