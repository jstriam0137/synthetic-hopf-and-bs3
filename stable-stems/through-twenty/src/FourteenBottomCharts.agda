{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenBottomCharts where

-- The two odd axes are supplied by the cubic lift and the Moore
-- comparison. Carry the result to the two neighbouring Hopf fibres.
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import ThirteenLow using (module Hopf)
open import FourteenThirdCircle using (G)
open import FourteenThirdComplete using (P)
open import FourteenThirdIntegral using (exponent)
open import FourteenThirdBinary using (torsion)
import FourteenThirdBound as Bound
import FourteenThirdComplete as Three
import FourteenThirdFiveMark as Five
import CubicMarked

module Ternary = Three.Mark CubicMarked.root using (chart)

seventeen-three : GroupEquiv P G
seventeen-three = compGroupEquiv
  (GroupEquivDirProd idGroupEquiv (GroupEquivDirProd Ternary.chart idGroupEquiv))
  (Bound.Split.chart exponent torsion Five.chart)

seventeen-two : GroupEquiv P (π'Gr 16 (S₊∙ 2))
seventeen-two = compGroupEquiv seventeen-three (Hopf.chart 14)

eighteen-four : GroupEquiv ((C 2 ⊕ C 504) ⊕ P) (π'Gr 17 (S₊∙ 4))
eighteen-four = compGroupEquiv (GroupEquivDirProd (All.eighteen-seven complete) seventeen-three)
  (quaternionic 16)
