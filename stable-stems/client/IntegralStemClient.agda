{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralStemClient where

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import BS3OctonionicProjection using (projection; spherical)
import StableStems.Unstable as U

eleven-six : GroupEquiv (π'Gr 10 (S₊∙ 6)) ℤGroup
eleven-six = U.eleven-six

fifteen-eight : GroupEquiv (π'Gr 14 (S₊∙ 8)) (DirProd ℤGroup (ℤGroup/ 120))
fifteen-eight = U.Given.fifteen-eight projection spherical
