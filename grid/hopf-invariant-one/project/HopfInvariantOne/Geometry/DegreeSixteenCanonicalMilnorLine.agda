{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenCanonicalMilnorLine where

import HopfInvariantOne.Geometry.DegreeSixteenProjectiveFunctional as Functional
import HopfInvariantOne.Geometry.DegreeSixteenPrimitiveCobarComparison as Comparison

open Comparison.From Functional.raw Functional.top Functional.zero-prefix public
  using (Continuation; presentation; primitive-form; module Actual)
