{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddRise17 where

-- Propagation in the seventeenth diagonal from S⁹, using just
-- the ordinary double-suspension comparisons in diagonal sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import GeneratedFrames using (Generated)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (Inverse)
import FiniteCancellation
import PrimaryVanishing
import OddGraph16 as O
import WordDivision

module R = Stem 17 using (G; stabilize)
V = Group→AbGroup (R.G 0) (π'-comm 34 {A = S₊∙ 19})
record Lower (m : ℕ) : Type₀ where
  field
    nine : Free m (π'Gr 24 (S₊∙ 9))
    eleven : Free m (π'Gr 26 (S₊∙ 11))
    thirteen : Free m (π'Gr 28 (S₊∙ 13))
    fifteen : Free m (π'Gr 30 (S₊∙ 15))
    seventeen : Free m (π'Gr 32 (S₊∙ 17))

module At (m : ℕ) (u : Inverse m 2) (low : Lower m)
  (nine : Divisible m (π'Gr 25 (S₊∙ 9))) where
  abstract
    eleven : Divisible m (π'Gr 27 (S₊∙ 11))
    eleven = WordDivision.At.lift 6 21 m (O.From9.test m u) (Lower.nine low) nine

    thirteen : Divisible m (π'Gr 29 (S₊∙ 13))
    thirteen = WordDivision.At.lift 8 23 m (O.From11.test m u) (Lower.eleven low) eleven

    fifteen : Divisible m (π'Gr 31 (S₊∙ 15))
    fifteen = WordDivision.At.lift 10 25 m (O.From13.test m u) (Lower.thirteen low) thirteen

    seventeen : Divisible m (π'Gr 33 (S₊∙ 17))
    seventeen = WordDivision.At.lift 12 27 m (O.From15.test m u) (Lower.fifteen low) fifteen

    nineteen : Divisible m (π'Gr 35 (S₊∙ 19))
    nineteen = WordDivision.At.lift 14 29 m (O.From17.test m u) (Lower.seventeen low) seventeen

    free : Generated V → Free m (R.G 0)
    free gen = FiniteCancellation.At.cancel V m gen nineteen

    stable : Generated V → (k : ℕ) → Free m (R.G k)
    stable gen k = PrimaryVanishing.At.via m (R.stabilize k) (free gen)
