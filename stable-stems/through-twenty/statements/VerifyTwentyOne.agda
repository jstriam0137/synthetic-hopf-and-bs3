{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VerifyTwentyOne where

-- The Hopf fibration identifies this first case with the preceding
-- diagonal on S³.

open import Summary using (StemTwentyOne)
import TwentyThird

diagonal : StemTwentyOne
StemTwentyOne.twenty-three-two diagonal = TwentyThird.twenty-three-two
