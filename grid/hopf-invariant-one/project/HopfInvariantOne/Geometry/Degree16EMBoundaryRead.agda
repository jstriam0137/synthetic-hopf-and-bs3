{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree16EMBoundaryRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.ConnectedCohomologyInjective as I
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.EMCohomologyStableRange as Range

private
  module T = Range.At 15 using (A; B; counit; connected)
  module S = LES.Suspension ℤ/2 32 using (up; down; up-down)
  module J = I.At ℤ/2 33 T.counit T.connected using (faithful)
read : coHomRed 33 ℤ/2 T.B → coHomRed 32 ℤ/2 T.A
read x = S.down .fst (coHomFun∙ 33 T.counit x)
abstract
  faithful : (x y : coHomRed 33 ℤ/2 T.B) → read x ≡ read y → x ≡ y
  faithful x y p = J.faithful x y (sym (S.up-down (coHomFun∙ 33 T.counit x))
    ∙ cong (S.up .fst) p ∙ S.up-down (coHomFun∙ 33 T.counit y))
