{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthBottom where

-- The two axes in the quaternionic splitting and their cross term
-- bound the James kernel, removing the primary restriction.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent)
import RimSphere
import RimPairs
import RimSixteen
import TwelfthFinish
import TwelfthIntegralBottom as I
import ChosenCharts as C

abstract
  cofiber : Exponent 16 (π'Gr 15 RimSphere.Q)
  cofiber = RimSixteen.bound (RimPairs.bound (Chart.period 1 _ (sixth-stem 3)))

  kernel : I.Condition
  kernel = TwelfthFinish.condition cofiber

open I.From kernel public using (all; three; four)

private
  K = DirProd (ℤGroup/ 2) (ℤGroup/ 2)
  P = DirProd (ℤGroup/ 2) K

module With (c : C.All) where
  open C.All c using (twelve-three; sixteen-seven)
  abstract
    fifteen-three : GroupEquiv K (π'Gr 14 (S₊∙ 3))
    fifteen-three = compGroupEquiv twelve-three three

    sixteen-four : GroupEquiv (DirProd (DirProd P (ℤGroup/ 2)) K) (π'Gr 15 (S₊∙ 4))
    sixteen-four = compGroupEquiv (GroupEquivDirProd sixteen-seven twelve-three) four
