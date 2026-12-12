{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SelfJoinClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import StableStems.QuaternionicSquare as Q
import StableStems.Range as Range

module R = Range.Stem 6

twice-is-zero : pos 2 ℤ[ R.G 0 ]· Q.sixth-class ≡ GroupStr.1g (snd (R.G 0))
twice-is-zero = Q.twice-sixth

marked-after-suspension : fst (fst (R.stabilize 3)) Q.sixth-class ≡ ∣ Q.self-join ∣₂
marked-after-suspension = Q.three-suspensions
