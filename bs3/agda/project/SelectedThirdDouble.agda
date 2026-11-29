{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SelectedThirdDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import SyntheticGeometry.BS3.SyntheticS3Delooping as D
import SyntheticGeometry.BS3.Selected.Closed as C
import MarkedFinalDouble as Double

private
  module Third = Double.Along.With D.BS3∙ D.sphere-to-loops C.product C.associate
    using (marked)

selected : Double.Marked
selected .Double.Marked.multiply = C.octonion-product
selected .Double.Marked.unit-left = C.octonion-left-unit
selected .Double.Marked.unit-right = C.octonion-right-unit
selected .Double.Marked.family = C.Family
selected .Double.Marked.at-north = Cubical.HITs.Sn.Base.ptSn 7
selected .Double.Marked.total = C.total
selected .Double.Marked.projection = C.projection
selected .Double.Marked.base-fiber = C.base-fiber
selected .Double.Marked.fibers = C.all-fibers

three-doublings : Double.Marked
three-doublings = Third.marked i1

agreement : selected ≡ three-doublings
agreement i = Third.marked i

projection : S₊∙ 15 →∙ S₊∙ 8
projection = three-doublings .Double.Marked.projection

projection-agrees : C.projection ≡ projection
projection-agrees = cong Double.Marked.projection agreement
