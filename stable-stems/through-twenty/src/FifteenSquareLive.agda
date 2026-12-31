{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSquareLive where

-- The finite obstruction in dimension fifteen suffices here.
-- Reuse the multiplication in the BS³ construction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Homotopy.Group.Base using (1π')
open import OctonionicMultiplication using (octonionic-hspace)
open import HopfInvariantOne.Geometry.FiniteJoinFifteenExclusion using (excludes-fifteen)
import SquareOrder
import HopfKernel.Brunerie as W

abstract
  impossible : HSpace (S₊∙ 15) → ⊥
  impossible = excludes-fifteen octonionic-hspace

  nonzero : W.Critical.square 13 ≡ 1π' 29 → ⊥
  nonzero p = T.rec isProp⊥ impossible (SquareOrder.FoldExtension.On.extend 13 p)
