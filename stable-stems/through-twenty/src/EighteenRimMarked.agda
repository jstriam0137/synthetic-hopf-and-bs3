{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimMarked where

-- Integral charts with the odd stable summand and with the
-- corrected Whitehead axis in the remaining Hopf direction.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import EighteenBinaryBounds using (A)
open import EighteenRimChoice public using (generator; marked)
open import NuStarChosenSixteen using (section)
open import EighteenRimSplitting using (Upper; Lower; module With)

module Charts = With generator marked section using (on₁₃; on₁₄; on₁₅; on₁₆; stable₁₅)
open Charts public using (on₁₃; on₁₄; on₁₅; on₁₆; stable₁₅)

thirty-one-thirteen : GroupEquiv Lower (A 13)
thirty-one-thirteen = on₁₃

thirty-two-fourteen : GroupEquiv Lower (A 14)
thirty-two-fourteen = on₁₄

thirty-three-fifteen : GroupEquiv Lower (A 15)
thirty-three-fifteen = on₁₅

thirty-four-sixteen : GroupEquiv Upper (A 16)
thirty-four-sixteen = on₁₆
