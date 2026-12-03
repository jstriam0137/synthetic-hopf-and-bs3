{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSixStageShiftedArrow where

open import Cubical.Foundations.Prelude
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Comparison.Homology as H

private
  module F = Sphere.Window.At 53 17 (36 , refl) 5 using (first; continuation; module I)
  module T = Stages.Window 53 17 (36 , refl) using (Tower)
Continuation = T.Tower 5 F.I.S.next
presentation = F.continuation
module Actual (tail : Continuation) where
  private
    module R = Six.Window.Selected 53 17 (36 , refl) (F.first , tail) using (actual)
    module S = Real.SixLayerRealization R.actual using (earlyTower)
  module Q = Shift.Window S.earlyTower 70 using (source; target; geometric-d₂)
  module SH = H.Construction Q.source using (Homology)
  module TH = H.Construction Q.target using (Homology; module Hg)
