{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OneChoice where

-- Fix the cubic coordinate once. The normalized binary Moore
-- lift is now both necessary and sufficient for all the charts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import ChosenCharts using (All)
open import MuClassification using (C₂)
open import MooreNormalized using (Normalized; pair; Separates; module Select; Test; Changes; module FromNull)
open import NineDetector using (Choice)
open import CubicMarked using (root)
import LiftChartSection as L
import StemComplete
import TwelfthSummary

assemble : Choice → All
assemble c = L.assemble (c , root)

charts : Normalized → All
charts u = assemble (invEq pair u)

twelfth : Normalized → TwelfthSummary.Coordinates
twelfth u = StemComplete.coordinates (charts u)

recover : All → Normalized
recover a = fst pair (fst (L.recover a))

abstract
  recovers : (u : Normalized) → recover (charts u) ≡ u
  recovers u = cong (λ z → fst pair (fst z)) (L.section (invEq pair u , root)) ∙ secEq pair u

tag : (d : Normalized → fst C₂) → Separates d → All
tag d sep = assemble (Select.complement d sep)

on-paths : (d : Test) → Changes d → All
on-paths d sep = assemble (FromNull.complement d sep)

-- The geometric reformulation does not constrain the top cell.
-- A point anywhere over 120σ suffices, and charts supply such a point.
open import MooreEta using (mark)
open import MooreEtaCell using (Target; forget)
open import MooreMiddleCell using (middle; extends)
open import MooreNormalized using (value)
import MooreMiddleLift

OverMark = Σ[ z ∈ fst Target ] fst middle z ≡ mark

from-middle : OverMark → All
from-middle (z , p) = assemble (MooreMiddleLift.At.complement z p)

to-middle : All → OverMark
to-middle a = fst forget (value x) , extends (value x) ∙ snd (fst x)
  where
  x = recover a
