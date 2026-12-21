{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemFrontier where

open import StemChoices public
import MooreEtaIso
import MooreNormalized
import PolarizedBracket
import TerminalOrder
import FrontierCharts
import ThirteenShuffle
import ThirteenParity
import ThirteenImage
import ConeDetection
import EightThree
import FourfoldToda
import EtaSigmaBracket
import EpsilonObstruction
import KappaImage
import ConeCriterion

module GeneratorChoices where
  module Moore = MooreEtaIso
  module Binary = MooreNormalized
  module Terminal = PolarizedBracket
  module Cubic = TerminalOrder
  module Charts = FrontierCharts

module ThirteenProducts where
  module Shuffle = ThirteenShuffle
  module Parity = ThirteenParity
  module Image = ThirteenImage
  module Cone = ConeDetection

module FourteenBrackets where
  module Mixed = EightThree
  module Fourfold = FourfoldToda
  module EtaSigma = EtaSigmaBracket
  module Epsilon = EpsilonObstruction
  module Obstruction = KappaImage
  module Cone = ConeCriterion
