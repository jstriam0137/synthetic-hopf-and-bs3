{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteJoinCutoffSeventeen where

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
import HopfInvariantOne.Geometry.Degree32FiniteJoinSpan as Span

abstract
  finite-base : HSpace (S₊∙ 7) → PT.∥ Base.Result ∥₁
  finite-base hs = Base.finite-base hs Span.covers
