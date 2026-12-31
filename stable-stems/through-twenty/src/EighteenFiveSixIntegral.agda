{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFiveSixIntegral where

-- The two groups have the same binary coordinates. On S⁶ the
-- Hopf projection contributes another factor of order three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquivDirProd; compGroupEquiv; idGroupEquiv)
open import ThreeByThree using (Period)
open import ChosenCharts using (C; _⊕_)
open import PrimeTransfer using (Reduced)
open import InvolutiveBasis using (Model)
open import EighteenSixExact using (A₅; A₆; c₅; c₆)
open import EighteenSixTernary using (basis; upper; module Source)
open import OddSphereFiniteness using (module Odd)
import OddTorsionTest
import EighteenAway
import EighteenFive
import EighteenSevenExponent
import ExponentTwentyFour

Five = Model ⊕ C 3
Six = Model ⊕ (C 3 ⊕ C 3)

private
  module A = ExponentTwentyFour.At c₅ EighteenSevenExponent.five using (module B; chart; full)
  module B = ExponentTwentyFour.At c₆ EighteenSevenExponent.six

module Given (reduced : Reduced 3 A₅) where
  abstract
    odd : (r : ℕ) (x : fst A₅) → Period (suc (2 · r)) A₅ x → Period 3 A₅ x
    odd = OddTorsionTest.At.three A₅ EighteenAway.At.five reduced EighteenFive.five

    five : (x : fst A₅) → Period 24 A₅ x
    five = A.full (Odd.bounded 1 17) odd

    six : (x : fst A₆) → Period 24 A₆ x
    six = B.halve (upper five)

  module With (fifth : GroupEquiv Model A.B.group) (sixth : GroupEquiv Model B.B.group)
    (t : GroupEquiv (C 3) Source.group) where
    twenty-three-five : GroupEquiv Five A₅
    twenty-three-five = A.chart fifth t five

    twenty-four-six : GroupEquiv Six A₆
    twenty-four-six = B.chart sixth
      (compGroupEquiv (GroupEquivDirProd idGroupEquiv t) basis) six
