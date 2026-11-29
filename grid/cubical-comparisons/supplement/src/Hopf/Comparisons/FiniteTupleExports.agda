{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Comparisons.FiniteTupleExports where

import Hopf.Spheres.Complex as C
import Hopf.Spheres.Quaternionic as H
import Hopf.Spheres.Octonionic as O
open import Hopf.Spheres.Index using (octonionic⁺)
import BrunerieDiagnostic.UniformBrunerie as Brunerie
import BrunerieDiagnostic.UniformCircle as Circle
import HopfStable.QuaternionicShortExact as Sequence
import HopfStable.Quaternionic as Quaternionic
import HopfStable.PositiveHopf as Positive
import HopfStable.StableTowers as Towers
import HopfStable.StableApplications as Stable
import HopfStable.ComplexGenerator as Generator

module Complex where
  projection = Circle.Construction.projection-pointed C.T.e C.T.M.multiply C.Axes.leftTranslation C.Axes.rightTranslation
  number = Brunerie.Construction.uniform-Brunerie-number C.T.e C.T.M.multiply C.Axes.leftTranslation C.Axes.rightTranslation
  numberIsTwo = Brunerie.Construction.uniform-Brunerie-number-is-two C.T.e C.T.M.multiply C.Axes.leftTranslation C.Axes.rightTranslation
  generator = Generator.Construction.uniform-generator-under-reproduced-presentation C.T.e C.T.M.multiply C.Axes.leftTranslation C.Axes.rightTranslation
  stableOrder = Stable.Complex.stable-hopf-order-two C.T.e C.T.M.multiply C.Axes.leftTranslation C.Axes.rightTranslation

module Quaternions where
  projection = Quaternionic.Construction.projection-pointed H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  first = Quaternionic.Construction.degree-to-hopf H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  boundary = Quaternionic.Construction.connecting7 H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  injection = Sequence.Construction.degree-to-hopf-injective H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  exact = Quaternionic.Construction.integer-exact-at-pi7S4 H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  surjection = Quaternionic.Construction.connecting7-surjective H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation
  conditionalOrder = Stable.Quaternionic.Completion.stable-hopf-order24 H.T.e H.T.M.multiply H.Axes.leftTranslation H.Axes.rightTranslation

module Octonions where
  projection = Positive.Construction.projection-pointed octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  degree = Positive.Construction.degree-to-hopf octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  degreeOne = Positive.Construction.degree-one-is-hopf octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  class = Positive.Construction.hopf-class octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  suspended = Positive.Construction.suspended-hopf-class octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  suspendedDegreeOne = Positive.Construction.suspended-degree-one-is-hopf octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  fibre = Positive.Construction.fibre-merely-pointed-sphere octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  fibreGroups = Positive.Construction.fibre-groups-merely-spherical octonionic⁺ O.T.e O.T.M.multiply O.Closed.Axes.leftTranslation O.Closed.Axes.rightTranslation
  stableClass = Towers.Octonionic.Class.equivalence-carries-class suspended
