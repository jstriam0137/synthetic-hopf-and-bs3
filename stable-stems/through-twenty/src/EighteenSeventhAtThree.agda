{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSeventhAtThree where

-- The two possibilities for the 3-primary subgroup are separated
-- by the double suspension of the marked ternary class on S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import SeventhRimExtension using (E²)
open import SeventhRimChart using (module Primary)
open import EighteenSeventhRim using (module Given)
import EighteenFiveSixIntegral
import EighteenFifthAtThree as Five
import EighteenFifthWitness as W

module Result = Given (EighteenFiveSixIntegral.Given.five Five.reduced)
open Result public using (choice; reduced)

abstract
  one : isInKer E² W.value → T.∥ GroupEquiv (C 3) Primary.group ∥₁
  one = Result.one Five.chart W.value W.period W.nonzero

  two : ¬ isInKer E² W.value → T.∥ GroupEquiv (C 3 ⊕ C 3) Primary.group ∥₁
  two = Result.two-lines Five.chart W.value W.period
