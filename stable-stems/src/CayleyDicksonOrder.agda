{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CayleyDicksonOrder where

-- Use the two-primary calculation directly on the chosen pointed map.
-- The remaining input to the cyclicity argument is the test at eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; idIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙; ptSn)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import CayleyDicksonPointedProjection as Hopf
import StemThree.QuaternionicFiniteBound as Finite
import StemThree.QuaternionicUpperBound as Upper
import StemThree.SphereThomSqFour as Thom
import StemThree.HopfTwoPrimary as Two
import StemThree.Cyclic24 as Cyclic

G = π'Gr 7 (S₊∙ 5)
x = Hopf.suspended-hopf-class

private
  l : isEquiv (CD.sphere3-multiply (ptSn 3))
  l = subst isEquiv (sym (funExt CD.sphere3-unit-left)) (idIsEquiv _)
  r : isEquiv (λ a → CD.sphere3-multiply a (ptSn 3))
  r = subst isEquiv (sym (funExt CD.sphere3-unit-right)) (idIsEquiv _)
  module U = Hopf.Q.Hopf.Uniform
  module Primary = Two.On Hopf.projection-pointed
    (Thom.Family.witness U.family U.northChart U.totalEquiv)
  module Bound = Upper.Construction (ptSn 3) CD.sphere3-multiply l r
  module Size = Finite.Construction (ptSn 3) CD.sphere3-multiply l r

abstract
  period : pos 24 ℤ[ G ]· x ≡ 1π' 8
  period = Bound.twenty-four-suspension-zero

  twelve-nonzero : ¬ (pos 12 ℤ[ G ]· x ≡ 1π' 8)
  twelve-nonzero = Primary.twelve-x-nonzero

module GivenNonzero (detected : ¬ (pos 8 ℤ[ G ]· x ≡ 1π' 8)) where
  private
    module Gen = Cyclic.Generated G x period twelve-nonzero detected

  abstract
    equivalence : GroupEquiv (ℤGroup/ 24) G
    equivalence = Gen.equivalence Size.stem-bound

    at-one : fst (fst equivalence) (1 , tt) ≡ x
    at-one = Gen.at-one Size.stem-bound
