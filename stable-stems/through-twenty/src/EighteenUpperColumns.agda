{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenUpperColumns where

-- The two known kernel generators one degree below force the
-- next two suspensions to be onto. The even square supplies the third.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate)
open import SeventeenRimColumns using (wη; wη²; killed₁₆; killed₁₇)
open import SeventeenUpperPassage using (first-live; second-live)
import JamesSuspension
import SquareOrder
import HopfKernel.Brunerie as W

module Sixteen = JamesSuspension.Next 14 31
module Seventeen = JamesSuspension.Next 15 32
module Eighteen = JamesSuspension.Next 16 33
module Nineteen = W.Critical 17
A₁₆ = π'Gr 33 (S₊∙ 16)
A₁₇ = π'Gr 34 (S₊∙ 17)
A₁₈ = π'Gr 35 (S₊∙ 18)
A₁₉ = Nineteen.G
E₁₆ = Sixteen.E
E₁₇ = Seventeen.E
E₁₈ = Eighteen.E
E₁₉ = Nineteen.E
w = Nineteen.square
rise = iterate 33 15 3
from-seventeen = iterate 34 16 2

abstract
  sixteen : isSurjective E₁₆
  sixteen = Sixteen.InRange.from-kernel (13 , refl) (12 , refl)
    (Chart.bound 1 (Stem.G 2 27) (second-stem 27)) wη² killed₁₆ second-live

  seventeen : isSurjective E₁₇
  seventeen = Seventeen.InRange.from-kernel (15 , refl) (14 , refl)
    (Chart.bound 1 (Stem.G 1 30) (first 30)) wη killed₁₇ first-live

  eighteen : isSurjective E₁₈
  eighteen = Eighteen.InRange.onto (17 , refl) (16 , refl)
    (JamesSuspension.Integral.injective 34 Eighteen.J.W.w (SquareOrder.EvenSquare.On.infinite 16 tt))

  upper : isSurjective from-seventeen
  upper = compSurjective E₁₇ E₁₈ seventeen eighteen

  onto : isSurjective rise
  onto = compSurjective E₁₆ from-seventeen sixteen upper
