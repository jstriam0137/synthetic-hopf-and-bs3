{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdBound where

-- Multiplication by 8 on the third stem has at most three values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; idIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound)
import StemSeven.EightImage as Image
import CayleyDicksonOrder as Order
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import StemThree.QuaternionicFiniteBound as Finite

private
  l : isEquiv (CD.sphere3-multiply (ptSn 3))
  l = subst isEquiv (sym (funExt CD.sphere3-unit-left)) (idIsEquiv _)
  r : isEquiv (λ a → CD.sphere3-multiply a (ptSn 3))
  r = subst isEquiv (sym (funExt CD.sphere3-unit-right)) (idIsEquiv _)
  module F = Finite.Construction (ptSn 3) CD.sphere3-multiply l r

abstract
  third : ImageBound 3 (pos 8 ℤ[ π'Gr 7 (S₊∙ 5) ]·_)
  third = Image.On.Using.small Order.G Order.x Order.period Order.twelve-nonzero F.stem-bound
    (π'-comm 6 {A = S₊∙ 5})
