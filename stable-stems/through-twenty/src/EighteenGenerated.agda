{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenGenerated where

-- The seventeenth stable stem is finite before choosing its
-- coordinates. This opens the finite-generation argument at 18.
open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base using (isFinSet)
open import GeneratedFrames using (Generated)
open import FiniteStableGroups using (Inputs)
open import StableInduction using (V; generate)
import FiniteSphere
import SeventeenGenerated
import SeventeenCubic

private module D = FiniteSphere.Stem 17 SeventeenGenerated.below

abstract
  finite : isFinSet (fst (V 17))
  finite = D.finite 1 SeventeenCubic.nineteen

  below : Inputs 18
  below = D.next finite

  generated : Generated (V 18)
  generated = generate 18 below
