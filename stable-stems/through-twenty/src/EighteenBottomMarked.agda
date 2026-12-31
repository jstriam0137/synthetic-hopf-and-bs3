{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBottomMarked where

-- The two Hopf splittings give the adjacent S² and S⁴ groups
-- from the same integral chart on π₂₁(S³).
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import FifteenComplete using (twenty-two-seven)
open import EighteenLowMarked using (third)
open import EighteenThirdIntegral using (P; Q; module With)

open With third public using (twenty-one-three; twenty-one-two; binary; ternary)

twenty-two-four : GroupEquiv Q (π'Gr 21 (S₊∙ 4))
twenty-two-four = With.twenty-two-four third twenty-two-seven
