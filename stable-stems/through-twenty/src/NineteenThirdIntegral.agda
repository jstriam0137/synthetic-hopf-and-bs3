{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdIntegral where

-- The two Hopf fibrations propagate the chart on S³ to S² and S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import UnstableClient using (quaternionic)
open import ThirteenLow using (module Hopf)
open import UnstableInduction using (module At)
open import OddSphereFiniteness using (module Odd)
open import FirstPrimeCharts using (module Eleven)
open import PrimeTransfer using (Reduced)
open import PlaneExtension using (Line)
open import SixteenEightChart using (Q)
open import SixteenSelectedCharts using (twenty-three-seven)
open import EighteenLowerBounds using (five)
open import NineteenThirdTransition using (G)
import EighteenFiveSixMarked
import EighteenFourthKernel
import NineteenThirdBinary
import NineteenThirdChart
import NineteenRhoLift
import NineteenThirdTernary as Ternary
import NineteenUnstableAssembly as Sum
import NineteenOddSupport as Support
import NineteenFive
import NineteenOddFactors

P = Line ⊕ Sum.Odd
R = Q ⊕ P
module Binary = NineteenThirdBinary.From (EighteenFourthKernel.three five 2)
  EighteenFiveSixMarked.Both.five NineteenRhoLift.exists
module I = Eleven.Odd 0 using (at-one; chart; generator; reduced)
private
  module X = Sum.At (At.G 1 19) 1 using (module Given)
  module Away = Support.At G NineteenFive.three NineteenOddFactors.Seven.three
    (λ i h → Support.High.odd i h 0) using (outside)
  abstract
    small : Reduced 4 G
    small x e = Binary.reduced 4 x (multiply G x 4 4 ∙ e)
  module S = X.Given (Odd.bounded 0 18) small Away.outside
    I.reduced Ternary.reduced I.chart Ternary.chart

module With (e : NineteenThirdChart.Chart) where
  module V = S.With e

  twenty-two-three : GroupEquiv P G
  twenty-two-three = V.table

  twenty-two-two : GroupEquiv P (π'Gr 21 (S₊∙ 2))
  twenty-two-two = compGroupEquiv twenty-two-three (Hopf.chart 19)

  twenty-three-four : GroupEquiv R (π'Gr 22 (S₊∙ 4))
  twenty-three-four = compGroupEquiv (GroupEquivDirProd twenty-three-seven twenty-two-three)
    (quaternionic 21)

  abstract
    binary : (i : fst Line) →
      fst (fst twenty-two-three) (i , fzero , fzero) ≡ fst (fst (fst e) i)
    binary = V.binary

    eleven : fst (fst twenty-two-three) ((fzero , fzero) , fone , fzero) ≡ I.generator
    eleven = V.eleven ∙ I.at-one

    three : fst (fst twenty-two-three) ((fzero , fzero) , fzero , fone) ≡ Ternary.generator
    three = V.three fone

abstract
  twenty-two-three : T.∥ GroupEquiv P G ∥₁
  twenty-two-three = T.map With.twenty-two-three Binary.exists

  twenty-two-two : T.∥ GroupEquiv P (π'Gr 21 (S₊∙ 2)) ∥₁
  twenty-two-two = T.map With.twenty-two-two Binary.exists

  twenty-three-four : T.∥ GroupEquiv R (π'Gr 22 (S₊∙ 4)) ∥₁
  twenty-three-four = T.map With.twenty-three-four Binary.exists
