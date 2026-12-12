{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3MarkedProjection where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import MarkedDouble
open import BS3OctonionicProjection using (projection)

module D = Supplements.Construction Polar.agreement using
  (BS3∙; sphere-to-loops; module Plane; module Octonion)
module Data = MarkedDouble.At D.BS3∙ D.sphere-to-loops
open Data public using (module Clutching; module C; module Meridian; module Action)

abstract
  projection-path : projection ≡ Clutching.projection
  projection-path = Data.projection-path

  action-path : projection ≡ Meridian.projection
  action-path = Data.action-path
