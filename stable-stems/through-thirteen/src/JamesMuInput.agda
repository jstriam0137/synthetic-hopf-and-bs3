{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesMuInput where

-- The marked chart on S³ is recovered from the explicit simultaneous
-- equivalences, independently of any chosen Moore representative.
open import Cubical.Foundations.Prelude
open import MuClassification using (SplitCharts)
import NinthCharts
import LiftChartSection
import RimProjection

choice : SplitCharts
choice = NinthCharts.Charts.low (fst (LiftChartSection.recover RimProjection.complete))
