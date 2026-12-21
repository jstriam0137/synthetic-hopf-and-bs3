{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FrontierCharts where

-- The two remaining tests are independent. The first is a binary
-- tag on the two normalized lifts. The second is the proposition
-- that zero is absent from a particular integral Toda bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import ChosenCharts using (All)
open import MuClassification using (C₂)
open import MooreNormalized using (Normalized; pair; Separates; module Select; Test; Changes; module FromNull)
open import NineDetector using (Choice)
open import TerminalOrder using (Nonzero; root)
import LiftChartSection as L
import StemComplete
import TwelfthSummary

module Using (c : Choice) (nz : Nonzero) where
  data-pair : L.Data
  data-pair = c , root nz

  charts : All
  charts = L.assemble data-pair

  twelfth : TwelfthSummary.Coordinates
  twelfth = StemComplete.coordinates charts

  recovers : L.recover charts ≡ data-pair
  recovers = L.section data-pair

module FromLift (u : Normalized) (nz : Nonzero) = Using (invEq pair u) nz

module Tag (d : Normalized → fst C₂) (sep : Separates d) (nz : Nonzero) =
  Using (Select.complement d sep) nz

module OnPaths (d : Test) (sep : Changes d) (nz : Nonzero) =
  Using (FromNull.complement d sep) nz
