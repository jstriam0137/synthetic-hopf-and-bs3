{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.PositiveQuarterLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (isSetBool)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (πGr)
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (module Reader)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (isSetFin)
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as Oriented
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as Triangle
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as Subgroups
import SyntheticGeometry.BS3.LowerGeometry.NestedMark as Nested

private
  vertices-set : (U : C.Base) → isSet (C.Vertices U)
  vertices-set U = PT.rec isPropIsSet
    (λ p → subst (λ U → isSet (C.Vertices U)) p
      (isOfHLevelRespectEquiv 2 (invEquiv C.vertices-at-origin)
        (isSet× isSetFin isSetBool))) (C.T.path-from-origin U)

module Based (t : F.FramesAt C.origin) where
  private
    module S = Subgroups.Family F.FramesAt t using (w; axis; rotation; module Ax)
    module Read = Reader R.rotation-group using (loop-coordinate)
    underlying : C.forget-sign C.origin Oriented.chosen ≡ S.axis
    underlying = isoFunInjective (equivToIso C.axes-at-origin) _ _
      (cong fst (secEq C.vertices-at-origin Triangle.pole)
        ∙ sym (secEq C.axes-at-origin (Triangle.pole .fst)))

  sign : C.Signs C.origin S.axis
  sign = Oriented.chosen , underlying
  module Cover = Nested.Nested
    (λ (w : F.Frames) → C.Vertices (w .fst)) (λ (w : F.Frames) → C.Axes (w .fst))
    (λ w → vertices-set (w .fst)) (λ w → O.axes-set (w .fst))
    (λ w → C.forget-sign (w .fst)) S.w S.axis Oriented.chosen underlying
    using (lift; module Inner; module Raw)

  private
    coordinate : (g : πGr 0 (F.Frames , S.w) .fst)
      → C.vertices-at-origin .fst (Cover.Raw.monodromy g)
        ≡ R.act (R.inverse (S.rotation .fst g)) Triangle.pole
    coordinate = ST.elim (λ _ → isProp→isSet (isSet× isSetFin isSetBool _ _))
      (λ p → Read.loop-coordinate R.act Oriented.chosen (cong fst p)
        ∙ cong (R.act (R.inverse (S.rotation .fst ST.∣ p ∣₂)))
          (secEq C.vertices-at-origin Triangle.pole))

  quarter-lifts : (g : S.Ax.L .fst) → S.rotation .fst (S.Ax.inclusion .fst g) ≡ Triangle.quarter
    → fiber (Cover.Inner.inclusion .fst) g
  quarter-lifts g turn = Cover.lift g (isoFunInjective (equivToIso C.vertices-at-origin) _ _
    (coordinate (S.Ax.inclusion .fst g)
      ∙ cong (λ r → R.act (R.inverse r) Triangle.pole) turn
      ∙ sym (secEq C.vertices-at-origin Triangle.pole)))
