{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFive where

-- The seventeenth diagonal on S⁵. The ambiguity in the chosen
-- S⁴ and S⁹ axes is kept under propositional truncation.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenFiveUpper where
  -- The correction c₁₁ is an η multiple of the marked twelfth
  -- class. The James invariant on S⁶ hits the latter, hence also the
  -- former. Together with odd vanishing this leaves at most the
  -- Whitehead coordinate in the incoming boundary.
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Algebra.Group.Morphisms
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import BinaryFlagChart using (Four)
  open import ThirteenUpperCharts using (twenty-four-eleven; module OnEleven)
  open import ThirteenJames using (c₁₁)
  open import SixHopfParity using (module L)
  open import LowProducts using (η)
  open import MuProduct using (module Right)
  open import SeventeenSixExact using (A₅; A₆; E₅; H; module On)
  open import SeventeenSixExponent using (Odd; module Twelve)
  import SixJames
  import BinaryAxisBound

  module At (odd : Odd) (six : GroupEquiv Four A₆)
    (h : SixJames.James) (p : SixJames.Agreement h) (onto : isSurjective (H h)) where
    private
      open On h p using (boundary; previous; following; annihilate)
      abstract
        last : isInKer boundary c₁₁
        last = T.rec (S.squash₂ _ _) (λ { (v , t) →
          cong (fst boundary) (sym (L.Right.natural 22 21 (η 19) h v
            ∙ cong (fst (Right.by-η (S₊∙ 11) 20)) t))
          ∙ following (fst (Right.by-η (S₊∙ 6) 20) v) }) (onto Twelve.generator)

    abstract
      bound : Bound 16 (fst A₅)
      bound = BinaryAxisBound.At.bound E₅ (H h) boundary six Twelve.eleven twenty-four-eleven
        (odd 1) previous annihilate onto (cong (fst boundary) OnEleven.correction ∙ last)

  abstract
    bound : Odd → GroupEquiv Four A₆ →
      ((h : SixJames.James) → SixJames.Agreement h → isSurjective (H h)) → Bound 16 (fst A₅)
    bound odd six all = T.rec (isPropBound _ _)
      (λ { (h , p) → At.bound odd six h p (all h p) }) SixJames.extension

open import KleinByKlein using (Model)

private module SeventeenFiveChart where
  -- The two James comparisons squeeze the image of E₄ between
  -- sixteen elements from below and sixteen from above. Its binary
  -- coordinates give the integral chart by finite exhaustion.
  open import Cubical.Relation.Nullary using (Discrete)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Morphisms
  open import StemThree.FiniteFamilyBound using (Bound)
  open import BinaryFlagChart using (Four)
  open import SeventeenFiveComparison using (A₄; B; E₄; module On)
  open import SeventeenSixExact using (A₅; A₆; H)
  open import SeventeenSixExponent using (Odd)
  open import EightFourReduction using (Q; N)

  import EightFourReduction
  import FiveJames
  import FiveFibre
  import SixJames

  module Given (dec : Discrete (fst A₅)) (odd : Odd) (six : GroupEquiv Four A₆)
    (all : (h : SixJames.James) → SixJames.Agreement h → isSurjective (H h)) where
    bound : Bound 16 (fst A₅)
    bound = SeventeenFiveUpper.bound odd six all

    module At (h : FiveFibre.James) (p : FiveFibre.Agreement h)
      (a : GroupEquiv Q A₄) (b : GroupEquiv N B) where
      open On h p using (i; d; divide; previous; lifts)
      module V = EightFourReduction.At (π'-comm 19 {A = S₊∙ 4}) E₄ i d divide previous lifts a b
      chart : GroupEquiv Model A₅
      chart = V.chart bound dec

    abstract
      twenty-two-five : T.∥ GroupEquiv Q A₄ ∥₁ → T.∥ GroupEquiv N B ∥₁ → T.∥ GroupEquiv Model A₅ ∥₁
      twenty-two-five u v = T.rec T.squash₁ (λ { (h , p) → T.map2 (At.chart h p) u v }) FiveJames.extension

open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import SeventeenSixExact using (A₅)
open import SeventeenUnstableOdd using (five)
open import SeventeenSix using (twenty-three-six)
open import SeventeenThirdIntegral using (twenty-one-four)
open import FourteenSevenEleven using (twenty-three-nine)
open import OddSphereFiniteness using (module Odd)

import SixteenFifthMono

module At = SeventeenFiveChart.Given (isFinSet→Discrete (Odd.finite 1 16)) five
  twenty-three-six SixteenFifthMono.At.surjective

abstract
  twenty-two-five : T.∥ GroupEquiv Model A₅ ∥₁
  twenty-two-five = At.twenty-two-five twenty-one-four twenty-three-nine
