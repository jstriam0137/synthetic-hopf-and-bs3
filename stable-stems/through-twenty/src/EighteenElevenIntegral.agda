{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenIntegral where

-- The H₁₃ test distinguishes two fourth roots. It enters the
-- injectivity argument only, so no choice of root is required.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import EighteenBinaryBounds using (A)
open import EighteenElevenChoices using (Long)
open import EighteenLambdaHopf using (marked)
import EighteenElevenMarked

module Chart = EighteenElevenMarked.With marked

twenty-nine-eleven : GroupEquiv Long (A 11)
twenty-nine-eleven = Chart.twenty-nine-eleven

open Chart public using (binary; on-two; on-four; on-eight; second)
