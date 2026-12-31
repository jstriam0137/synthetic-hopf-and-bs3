{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenOddPrimes where

-- Propagate divisibility through the odd spheres from S³.
-- At five only the first double suspension needs an exceptional
-- comparison. Its length-five test is shared with stem sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free; module At)
import OddGraph16 as O
import OddRise17
import WordDivision
import FiveDoubleNext
import SixteenThirdFive
import SixteenThirdAway
import SeventeenThirdPrimes as Third

module From (p : ℕ) (u : Inverse p 2) (v : Inverse p 3)
  (old-five : Free p (π'Gr 20 (S₊∙ 5))) (five : Divisible p (π'Gr 21 (S₊∙ 5))) where
  private
    abstract
      old-seven : Free p (π'Gr 22 (S₊∙ 7))
      old-seven = At.along p (O.E² 2) (O.From5.lift p u v (compose u u)) old-five

      old-nine : Free p (π'Gr 24 (S₊∙ 9))
      old-nine = At.along p (O.E² 4) (O.From7.lift p u v) old-seven

      old-eleven : Free p (π'Gr 26 (S₊∙ 11))
      old-eleven = At.along p (O.E² 6) (O.From9.lift p u) old-nine

      old-thirteen : Free p (π'Gr 28 (S₊∙ 13))
      old-thirteen = At.along p (O.E² 8) (O.From11.lift p u) old-eleven

      old-fifteen : Free p (π'Gr 30 (S₊∙ 15))
      old-fifteen = At.along p (O.E² 10) (O.From13.lift p u) old-thirteen

      old-seventeen : Free p (π'Gr 32 (S₊∙ 17))
      old-seventeen = At.along p (O.E² 12) (O.From15.lift p u) old-fifteen

      previous : OddRise17.Lower p
      previous = record
        { nine = old-nine
        ; eleven = old-eleven
        ; thirteen = old-thirteen
        ; fifteen = old-fifteen
        ; seventeen = old-seventeen
        }

  abstract
    seven : Divisible p (π'Gr 23 (S₊∙ 7))
    seven = WordDivision.At.lift 2 17 p (O.From5.test p u v (compose u u)) old-five five

    nine : Divisible p (π'Gr 25 (S₊∙ 9))
    nine = WordDivision.At.lift 4 19 p (O.From7.test p u v) old-seven seven

  open OddRise17.At p u previous nine public

module Away (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  private
    module A = SixteenThirdAway.At p u v w using (free)
    abstract
      old : Free p (π'Gr 20 (S₊∙ 5))
      old = At.along p (O.E² 0) (O.From3.lift p u v (compose u u) w) A.free

  abstract
    five : Divisible p (π'Gr 21 (S₊∙ 5))
    five = WordDivision.At.lift 0 15 p (O.From3.test p u v (compose u u) w)
      A.free (Third.Away.divide p u v w)

  open From p u v old five public

module Five where
  private

    abstract
      old : Free 5 (π'Gr 20 (S₊∙ 5))
      old = At.along 5 (O.E² 0) (FiveDoubleNext.division (Chart.period 23 _ (third-stem 0))) SixteenThirdFive.free

  abstract
    five : Divisible 5 (π'Gr 21 (S₊∙ 5))
    five = WordDivision.At.from-fibre 0 15 5 (FiveDoubleNext.divide (Chart.period 23 _ (third-stem 0)))
      SixteenThirdFive.free Third.five

  open From 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl) old five public
