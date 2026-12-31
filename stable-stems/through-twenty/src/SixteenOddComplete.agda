{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenOddComplete where

-- The odd torsion vanishes on the odd spheres from S⁵
-- onwards, hence also in all representatives of stable stem 16.
open import MultipleLift using (Divides)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
import FiveDoubleNext
import OddGraph16
import SixteenOdd

abstract
  division : Divides 5 (OddGraph16.E² 0)
  division = FiveDoubleNext.division (Chart.period 23 _ (third-stem 0))

open SixteenOdd.At division public
