{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FifteenFromFiniteWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
import HopfInvariantOne.Geometry.FifteenExclusionFromTwelve as Fifteen

abstract
  excludes : PT.∥ Base.Result ∥₁ → ¬ HSpace (S₊∙ 15)
  excludes b h = PT.rec isProp⊥ (λ { (r , s , o , w) → Fifteen.At.excludes r s o w h }) b
