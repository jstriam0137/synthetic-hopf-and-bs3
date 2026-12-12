{-# OPTIONS --safe --cubical --guardedness #-}
module CayleyDicksonTorusRestriction where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplement
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import TorusSmallRestriction as Small

module S = Supplement.Construction Polar.agreement
open Small.At S.BS3∙ S.Torus.maximal-torus (S.Torus.torus-fiber .fst)
  S.Torus.fiber-coordinate S.loops-sphere public
