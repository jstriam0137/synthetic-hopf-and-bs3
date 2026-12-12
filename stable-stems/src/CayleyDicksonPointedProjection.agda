{-# OPTIONS --safe --cubical --guardedness #-}
module CayleyDicksonPointedProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (ptSn)
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import HopfStable.Quaternionic as Hopf

module Q = Hopf.Construction (ptSn 3) Stage.sphere3-multiply
  (subst isEquiv (sym (funExt Stage.sphere3-unit-left)) (idIsEquiv _))
  (subst isEquiv (sym (funExt Stage.sphere3-unit-right)) (idIsEquiv _))
open Q public using (projection-pointed; suspended-hopf-class)
