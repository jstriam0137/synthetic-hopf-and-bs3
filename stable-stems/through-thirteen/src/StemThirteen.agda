{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemThirteen where

-- Completed twelfth diagonal, including the earlier chart interfaces.
open import StemComplete public

-- The pullback and the η₁₆ exact sequence on the five-sphere.
import ElevenEtaExact
import ElevenEtaPullback
import ElevenLiftChoice
import LiftChartSection
import FillingCharts
import QuadraticFillingChoices
import CubicFillingChoices
import CubicDegreeSystems
import CubicJoinAlpha

-- Stabilization, the remaining relation and the critical Hopf chart.
import ThirteenPresentation
import FourteenCoordinates

module FiveSphere where
  module Pullback = ElevenEtaPullback
  module Exact = ElevenEtaExact
  module Lifts = ElevenLiftChoice
  module Retraction = LiftChartSection
  module Normalization = FillingCharts
  module Quadratic = QuadraticFillingChoices
  module Cubic = CubicFillingChoices

module Thirteen where
  module Presentation = ThirteenPresentation
  module Critical = FourteenCoordinates
  module Toda = CubicJoinAlpha
