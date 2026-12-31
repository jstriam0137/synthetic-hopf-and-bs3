{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenOdd where

-- The exceptional comparison at length five is needed only for
-- the double suspension from S³ to S⁵ at the prime five.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import MultipleLift using (Divides)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (Period)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose; two)
import PrimaryVanishing as P
import OddGraph16 as O
import OddTorsionTest as Test
import SixteenThird as Low
import SixteenThirdFive as Fifth
import SixteenThirdAway as Away
import SixteenCubic as C

module R = Stem 16
G = R.G 0
Odd : Group₀ → Type₀
Odd H = (r : ℕ) → Free (suc (2 · r)) H

abstract
  third : (r : ℕ) (x : fst Low.G) → Period (suc (2 · r)) Low.G x → Period 3 Low.G x
  third = Test.At.three Low.G Away.At.free Low.reduced Fifth.free

private
  record Above (H : Group₀) : Type₁ where
    field
      away : (p : ℕ) → Inverse p 2 → Inverse p 3 → Inverse p 5 → Free p H
      five : Free 5 H

    odd : Free 3 H → Odd H
    odd t = Test.At.vanish H away t five

  abstract
    advance : {H K : Group₀} (f : GroupHom H K)
      → ((m : ℕ) → Inverse m 2 → Inverse m 3 → Divides m f)
      → Above H → Above K
    advance f test a = record
      { away = λ p u v w → P.At.along p f (test p u v) (Above.away a p u v w)
      ; five = P.At.along 5 f (test 5 (inverse 5 2 3 1 refl) (inverse 5 3 2 1 refl)) (Above.five a)
      }

module At (step : Divides 5 (O.E² 0)) where
  private
    a : Above (π'Gr 20 (S₊∙ 5))
    a = record
      { away = λ p u v w → P.At.along p (O.E² 0)
          (O.From3.lift p u v (compose u u) w) (Away.At.free p u v w)
      ; five = P.At.along 5 (O.E² 0) step Fifth.free
      }

    b : Above (π'Gr 22 (S₊∙ 7))
    b = advance (O.E² 2) (λ p u v → O.From5.lift p u v (compose u u)) a

    c : Above (π'Gr 24 (S₊∙ 9))
    c = advance (O.E² 4) O.From7.lift b

  abstract
    five : Odd (π'Gr 20 (S₊∙ 5))
    five = Above.odd a C.five

    seven : Odd (π'Gr 22 (S₊∙ 7))
    seven = Above.odd b C.seven

    nine : Odd (π'Gr 24 (S₊∙ 9))
    nine = Above.odd c C.nine

    eleven : Odd (π'Gr 26 (S₊∙ 11))
    eleven r = P.At.along _ (O.E² 6) (O.From9.lift _ (two r)) (nine r)

    thirteen : Odd (π'Gr 28 (S₊∙ 13))
    thirteen r = P.At.along _ (O.E² 8) (O.From11.lift _ (two r)) (eleven r)

    fifteen : Odd (π'Gr 30 (S₊∙ 15))
    fifteen r = P.At.along _ (O.E² 10) (O.From13.lift _ (two r)) (thirteen r)

    seventeen : Odd (π'Gr 32 (S₊∙ 17))
    seventeen r = P.At.along _ (O.E² 12) (O.From15.lift _ (two r)) (fifteen r)

    nineteen : Odd (π'Gr 34 (S₊∙ 19))
    nineteen r = P.At.along _ (O.E² 14) (O.From17.lift _ (two r)) (seventeen r)

    free : Odd G
    free r = P.At.via _ (invGroupEquiv (R.step 0)) (nineteen r)

    stable : (k : ℕ) → Odd (R.G k)
    stable k r = P.At.via _ (R.stabilize k) (free r)
