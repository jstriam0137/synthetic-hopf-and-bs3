{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenAway where

-- Double-suspension ascent in the eighteenth diagonal. The entry
-- point is S³ away from 2, 3 and 5, S⁵ at 5, and S¹¹ at 3.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StemSeven.TorsionTransfer using (Inverse)
open import StableStems.Range using (module Stem)
open import PrimaryVanishing using (Free)
import PrimaryVanishing as P
import OddWordRange as W
import EighteenThirdAway

module R = Stem 18
module High (p : ℕ) (u : Inverse p 2) (eleven : Free p (π'Gr 28 (S₊∙ 11))) where
  abstract
    thirteen : Free p (π'Gr 30 (S₊∙ 13))
    thirteen = W.At.above 17 8 p tt (W.one u) eleven

    fifteen : Free p (π'Gr 32 (S₊∙ 15))
    fifteen = W.At.above 17 10 p tt (W.one u) thirteen

    seventeen : Free p (π'Gr 34 (S₊∙ 17))
    seventeen = W.At.above 17 12 p tt (W.one u) fifteen

    nineteen : Free p (π'Gr 36 (S₊∙ 19))
    nineteen = W.At.above 17 14 p tt (W.one u) seventeen

    twenty-one : Free p (R.G 1)
    twenty-one = W.At.above 17 16 p tt (W.one u) nineteen

    free : Free p (R.G 0)
    free = P.At.via p (invGroupEquiv (R.step 0)) twenty-one

    stable : (k : ℕ) → Free p (R.G k)
    stable k = P.At.via p (R.stabilize k) free

module Middle (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (five : Free p (π'Gr 22 (S₊∙ 5))) where
  abstract
    seven : Free p (π'Gr 24 (S₊∙ 7))
    seven = W.At.above 17 2 p tt (W.three u v) five

    nine : Free p (π'Gr 26 (S₊∙ 9))
    nine = W.At.above 17 4 p tt (W.two u v) seven

    eleven : Free p (π'Gr 28 (S₊∙ 11))
    eleven = W.At.above 17 6 p tt (W.two u v) nine
  open High p u eleven public

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) where
  abstract
    three : Free p (π'Gr 20 (S₊∙ 3))
    three = EighteenThirdAway.At.free p u v w

    five : Free p (π'Gr 22 (S₊∙ 5))
    five = W.At.above 17 0 p tt (W.five u v w) three
  open Middle p u v five public
