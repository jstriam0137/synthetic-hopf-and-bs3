{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteJoinFifteenExclusion where

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Geometry.FifteenFromFiniteWitness as Fifteen
import HopfInvariantOne.Geometry.FiniteJoinCutoffSeventeen as Base

abstract
  excludes-fifteen : HSpace (S₊∙ 7) → ¬ HSpace (S₊∙ 15)
  excludes-fifteen hs = Fifteen.excludes (Base.finite-base hs)
