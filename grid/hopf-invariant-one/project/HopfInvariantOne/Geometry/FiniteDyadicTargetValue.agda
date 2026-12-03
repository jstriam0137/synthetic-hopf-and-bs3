{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteDyadicTargetValue where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicFrobenius as Degree
import HopfInvariantOne.Geometry.FiniteDyadicHopfWindow as Finite

module At (n j extra w : ℕ) (hs : HSpace (S₊∙ (suc n))) (degree : 2 + n ≡ Degree.twoPower j)
  (covers : 2 + n ≤ w) (room : w ≤ (3 + extra) + suc n) where
  open Finite.At n j extra w hs degree covers room public using (Continuation)
  module On (tail : Continuation) where
    open Finite.At.Actual n j extra w hs degree covers room tail public using (Target)
    private
      module S = Finite.At.Actual.S n j extra w hs degree covers room tail using (generator)
      module Q = Finite.At.Actual.S.Q n j extra w hs degree covers room tail using (geometric-d₂)
    value : Target .fst
    value = Q.geometric-d₂ .fst S.generator
    vanishes : value ≡ AbGroupStr.0g (Target .snd)
    vanishes = Finite.At.Actual.survives n j extra w hs degree covers room tail
