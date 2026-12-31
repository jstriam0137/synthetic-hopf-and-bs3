{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenAway where

-- The only possible odd primes on this diagonal are 3, 5 and 11.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.Group.Base using (π')
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import FifthPrimaryInputs using (two)
open import SeventhMooreGaps using (module Seven)
open import StableStems.Range using (module Stem)
open import PrimaryVanishing using (Free)
import PrimaryVanishing
import NineteenThirdAway
import NineteenOddRange
import MooreGap

private module T = MooreGap.At 11 7 18 (4 , refl) (3 , refl) (4 , refl) (3 , refl)

abstract
  moore-gap : isContr (π' 21 Seven.Y)
  moore-gap = T.gap 240 2 (inverse 7 240 4 137 refl) (inverse 2 7 1 3 refl)
    (Chart.period 239 _ (seventh-stem 4)) (two (eighth-stem 3))

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (k : Inverse p 11) where
  module A = NineteenOddRange.At p u v w
  module D = A.D
  module R = Stem 19
  module X = NineteenThirdAway.For p u v w k moore-gap

  abstract
    three : Free p (D.G 0)
    three = X.free

    five : Free p (D.G 1)
    five = D.free 1 A.five three

    seven : Free p (D.G 2)
    seven = D.free 2 A.seven three

    nine : Free p (D.G 3)
    nine = D.free 3 A.nine three

    eleven : Free p (D.G 4)
    eleven = D.free 4 A.eleven three

    thirteen : Free p (D.G 5)
    thirteen = D.free 5 A.thirteen three

    fifteen : Free p (D.G 6)
    fifteen = D.free 6 A.fifteen three

    seventeen : Free p (D.G 7)
    seventeen = D.free 7 A.seventeen three

    nineteen : Free p (D.G 8)
    nineteen = D.free 8 A.nineteen three

    twenty-one : Free p (D.G 9)
    twenty-one = D.free 9 A.twenty-one three

    stable : (j : ℕ) → Free p (R.G j)
    stable j = PrimaryVanishing.At.via p (R.stabilize j) twenty-one
