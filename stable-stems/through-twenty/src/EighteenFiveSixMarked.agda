{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFiveSixMarked where

-- The two 3-axes on S⁶ come from the degree-two Hopf section
-- and the suspension of the marked ternary class on S⁵.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import EighteenSixExact using (A₅; A₆)
open import EighteenFiveSixIntegral using (Five; Six; module Given)
open import EighteenBinaryMarked using (fifth; sixth)
import EighteenFifthAtThree as Ternary

module Both = Given Ternary.reduced
module Charts = Both.With fifth sixth Ternary.chart

twenty-three-five : GroupEquiv Five A₅
twenty-three-five = Charts.twenty-three-five

twenty-four-six : GroupEquiv Six A₆
twenty-four-six = Charts.twenty-four-six
