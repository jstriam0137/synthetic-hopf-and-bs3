{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenOddRange where

-- For odd p coprime to 15, every double suspension on the
-- nineteenth diagonal from S³ to S²¹ admits division by p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import StemSeven.TorsionTransfer using (Inverse)
import OddWordRange as W
import SuspensionDivision

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  module D = SuspensionDivision.At p 20 2

  abstract
    five : D.Test 1
    five = W.At.divides 18 0 p tt (W.five u v w)

    seven : D.Test 2
    seven = D.step 1 five (W.At.divides 18 2 p tt (W.three u v))

    nine : D.Test 3
    nine = D.step 2 seven (W.At.divides 18 4 p tt (W.two u v))

    eleven : D.Test 4
    eleven = D.step 3 nine (W.At.divides 18 6 p tt (W.two u v))

    thirteen : D.Test 5
    thirteen = D.step 4 eleven (W.At.divides 18 8 p tt (W.one u))

    fifteen : D.Test 6
    fifteen = D.step 5 thirteen (W.At.divides 18 10 p tt (W.one u))

    seventeen : D.Test 7
    seventeen = D.step 6 fifteen (W.At.divides 18 12 p tt (W.one u))

    nineteen : D.Test 8
    nineteen = D.step 7 seventeen (W.At.divides 18 14 p tt (W.one u))

    twenty-one : D.Test 9
    twenty-one = D.step 8 nineteen (W.At.divides 18 16 p tt (W.one u))
