{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenGenerated where

-- Finite generation of π₁₆ˢ, without a choice of fifteenth-stem generators.
open import Cubical.Foundations.Prelude hiding (lower)
open import FiniteApproximations using (product; FiniteType)
open import FiniteStableGroups using (finite; Inputs)
open import GeneratedFrames using (Generated)
open import StableInduction using (add; V; chart; generate)
open import FifteenGenerated using (below)
open import FifteenIntegral using (Model; fifteenth-stem)

private
  form : FiniteType (fst Model)
  form n = product (product (finite 32 n) (finite 2 n)) (product (finite 3 n) (finite 5 n))

abstract
  lower : Inputs 16
  lower = add 15 below (chart 15 {G = Model} form (fifteenth-stem 0))

  generated : Generated (V 16)
  generated = generate 16 lower
