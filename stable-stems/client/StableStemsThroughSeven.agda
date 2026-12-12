{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStemsThroughSeven where

-- In stem s, k = 0 starts with S^(s+2), and k counts further
-- suspensions. Each finite nonzero stem comes with the image of 1.
open import StableStems.ClassicalLow public using (first; first-at-one) renaming (degree to zeroth)
open import SecondStem public using (second-stem; second-stem-at-one)
open import StableStems.Third public using (third-stem; third-stem-at-one)
open import StableStems.Vanishing public using (fourth-stem; fifth-stem)
open import MarkedSixth public using (sixth-stem; sixth-stem-at-one; ν²)
open import MarkedSeventh public using (seventh-stem; seventh-stem-at-one; seventh; image-of-one; σ)
