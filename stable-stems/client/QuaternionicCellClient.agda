{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicCellClient where

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
import StableStems.QuaternionicBoundary as Q

six-three : GroupEquiv (ℤGroup/ 12) (π'Gr 5 (S₊∙ 3))
six-three = Q.six-three

seven-four : GroupEquiv (π'Gr 6 (S₊∙ 4)) (DirProd ℤGroup (ℤGroup/ 12))
seven-four = Q.seven-four

open Q public using (six-three-one; seven-four-β)
