{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenNineIntegral where

-- The two octonionic axes at two are supplemented by the
-- ternary class in the kernel of double suspension.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import EighteenEightBound using (A₉; c₉)
open import EighteenOctonionicCharts using (module Nine)
open import OddSphereFiniteness using (module Odd)
open import ThreeByThree using (Period)
import EighteenNinthLine
import ExponentTwentyFour
import OddTorsionTest
import EighteenAway
import EighteenFive

Model = (C 8 ⊕ C 2) ⊕ C 3
module A = ExponentTwentyFour.At c₉ Nine.exponent

abstract
  exponent : (x : fst A₉) → Period 24 A₉ x
  exponent = A.full (Odd.bounded 3 17) (OddTorsionTest.At.three A₉
    EighteenAway.At.nine EighteenNinthLine.reduced EighteenFive.nine)

chart : GroupEquiv (C 3) A.D.group → GroupEquiv Model A₉
chart e = A.chart Nine.chart e exponent

twenty-seven-nine : GroupEquiv Model A₉
twenty-seven-nine = chart EighteenNinthLine.nine
