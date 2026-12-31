{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSeven where

-- Transfer the four explicit coordinates through the octonionic
-- splitting, exchanging the two distinguished binary axes.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import BinaryFlagChart using (Four)
open import SeventeenEighthPassage using (A₇; A₈)
open import SeventeenEightOnto using (onto)
open import SeventeenNine using (twenty-six-nine)
open import SeventeenUnstableOdd using (seven)
open import OddSphereFiniteness using (module Odd)
import SeventeenSevenChart

module At = SeventeenSevenChart.Given (Odd.generated 2 16) seven onto twenty-six-nine

twenty-four-seven : GroupEquiv Four A₇
twenty-four-seven = At.twenty-four-seven

twenty-five-eight : GroupEquiv (C 6 ⊕ Four) A₈
twenty-five-eight = At.twenty-five-eight

open At public using (comparison; suspension; puncture; mark; coordinate)
