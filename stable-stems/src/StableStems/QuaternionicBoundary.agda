{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.QuaternionicBoundary where

import MixedCayleyDicksonGenerator as Generator
import StableStems.QuaternionicBoundaryCore as Core

open Core.FromGenerator Generator.equivalence Generator.at-one public
  using (six-three; six-three-one; seven-four; seven-four-β)
