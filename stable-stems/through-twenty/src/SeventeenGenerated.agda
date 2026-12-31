{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenGenerated where

-- Finite generation of π₁₇ˢ, without a choice of sixteenth-stem generators.
open import Cubical.Foundations.Prelude hiding (lower)
open import FiniteApproximations using (product; FiniteType)
open import FiniteStableGroups using (finite; Inputs)
open import GeneratedFrames using (Generated)
open import StableInduction using (add; V; chart; generate)
open import SixteenGenerated using (lower)
open import EighthClassification using (Klein)
open import SixteenIntegral using (sixteenth-stem)

private
  form : FiniteType (fst Klein)
  form n = product (finite 2 n) (finite 2 n)

abstract
  below : Inputs 17
  below = add 16 lower (chart 16 {G = Klein} form (sixteenth-stem 0))

  generated : Generated (V 17)
  generated = generate 17 below
