{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantPlane where

open import Cubical.Foundations.Prelude
import CayleyDicksonPlaneExtension as Plane
import MixedProjectiveMap as Map
import MixedProjectiveMapCross as Cross
import MixedSlantPullback as Pullback

module On (r : Plane.Extension) (k : Map.PlaneLift) where
  module Calculation = Pullback.On r k
  open Calculation public using (F; f; g; module Measure)
  degree-sixteen = Calculation.degree-sixteen Cross.square-is-signed-double-cross
