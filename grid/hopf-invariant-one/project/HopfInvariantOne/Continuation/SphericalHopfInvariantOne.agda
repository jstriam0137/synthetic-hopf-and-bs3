{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalHopfInvariantOne where

open import HopfInvariantOne.Target using (HopfInvariantOneStatement)
import HopfInvariantOne.Continuation.WangOneSidedObstruction as Wang
import HopfInvariantOne.Continuation.WangAdjacentSphericalStep as Step

classification : HopfInvariantOneStatement
classification = Wang.classification Step.At.On.From.excludes
