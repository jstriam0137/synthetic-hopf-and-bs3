{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicImage where

-- The ternary part of π₁₇(S³) is carried by compositions through
-- a class of order three in π₆(S³).
open import Cubical.Foundations.Prelude hiding (lift)
open import ThreeByThree using (Period)
open import ThirdCubicDescent using (G; Word; Charts; module Given)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
import FourteenThirdIntegral
import ThirteenThirdChart
import UnstableClient

charts : Charts
Charts.six-three charts = UnstableClient.six-three
Charts.sixteen-three charts = ThirteenThirdChart.sixteen-three
Charts.fifteen-five charts = All.fifteen-five complete
Charts.seventeen-seven charts = All.seventeen-seven complete
Charts.eighteen-seven charts = All.eighteen-seven complete
Charts.reduced charts = FourteenThirdIntegral.reduced₃

abstract
  lift : (x : fst G) → Period 3 G x → Word x
  lift = Given.lift charts
