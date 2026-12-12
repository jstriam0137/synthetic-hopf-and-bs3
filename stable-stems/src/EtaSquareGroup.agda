{-# OPTIONS --safe --cubical --guardedness #-}
module EtaSquareGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import EtaSquareDetection using (eta-square; eta-square-nonzero)
import TwoClassGroup

private
  module Calculation = TwoClassGroup.At (π'Gr 4 (S₊∙ 3))
    eta-square eta-square-nonzero five-three-choice

five-three : GroupEquiv (ℤGroup/ 2) (π'Gr 4 (S₊∙ 3))
five-three = Calculation.equivalence

five-three-at-one : fst (fst five-three) (1 , tt) ≡ eta-square
five-three-at-one = Calculation.at-one
