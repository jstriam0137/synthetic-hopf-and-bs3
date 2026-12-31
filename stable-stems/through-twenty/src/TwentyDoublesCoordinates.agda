{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyDoublesCoordinates where

-- The image of doubling on the stable twentieth stem.
-- Its element of order four is chosen by the low-sphere Toda
-- construction. The odd summand retains its original orientation.
open import TwentyChosenHalf public using (half; double; on-twenty-two)
import TwentyMarkedDoubles as D
open D public using (twice; onto; module Involutions)
open D.From half double public using
  (module Four; Root; two; exists; origin; other; fourth; chart; marked; module At)
