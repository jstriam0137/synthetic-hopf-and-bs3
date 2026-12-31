{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimIntegral where

-- The marked lift from S¹⁶ and the integral stable chart.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import EighteenIntegral using (erase; Model)
open import EighteenBinaryBounds using (A)
open import PeriodCharts using (along; both; period)
open import RelativeMultiple using (Killed)
import EighteenRimSplitting
import EighteenRimMarked as M

Lower = C 8 ⊕ Model
Upper = Lower ⊕ C 24

private
  include : GroupEquiv Lower EighteenRimSplitting.Lower
  include = GroupEquivDirProd idGroupEquiv erase

thirty-one-thirteen : GroupEquiv Lower (A 13)
thirty-one-thirteen = compGroupEquiv include M.on₁₃

thirty-two-fourteen : GroupEquiv Lower (A 14)
thirty-two-fourteen = compGroupEquiv include M.on₁₄

thirty-three-fifteen : GroupEquiv Lower (A 15)
thirty-three-fifteen = compGroupEquiv include M.on₁₅

thirty-four-sixteen : GroupEquiv Upper (A 16)
thirty-four-sixteen = compGroupEquiv (GroupEquivDirProd include idGroupEquiv) M.on₁₆

abstract
  eight : Killed 8 (A 13)
  eight = along 8 thirty-one-thirteen (both {C 8} {Model} 8 (period 7 1)
    (both {C 8} {C 2} 8 (period 7 1) (period 1 4)))
