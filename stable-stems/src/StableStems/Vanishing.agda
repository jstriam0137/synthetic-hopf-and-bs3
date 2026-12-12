{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.Vanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import StableStems.Range using (module Stem)
import StemSeven.FourthStem as Four
import StemSeven.FifthStem as Five

-- Each calculation starts one suspension into the stable range. Pull it
-- back once to recover the lowest stable sphere and then suspend forwards.
private
  from-stage-one : (s : ℕ) → isContr (fst (Stem.G s 1)) →
    (k : ℕ) → isContr (fst (Stem.G s k))
  from-stage-one s c k = isOfHLevelRespectEquiv 0 (fst (Stem.stabilize s k))
    (isOfHLevelRespectEquiv 0 (invEquiv (fst (Stem.step s 0))) c)

fourth-stem : (k : ℕ) → isContr (fst (Stem.G 4 k))
fourth-stem = from-stage-one 4 Four.fourth-stem

fifth-stem : (k : ℕ) → isContr (fst (Stem.G 5 k))
fifth-stem = from-stage-one 5 Five.fifth-stem
