{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenElevenIntegral where

-- Split off the triple Whitehead product on S¹⁰.
-- The Hopf kernel on S¹² contains the whole group on S¹¹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineBound using (E₉)
open import EighteenNineIntegral using (exponent)
open import EighteenElevenFourth using (from-nine)
open import EighteenElevenChoices using (Long; reduce; detects; Binary)
open import EighteenElevenMono using (injective)
open import EighteenTwelveDouble using (E₁₁; module J)
open import EighteenTwelveIntegral using (kernel)
open import DyadicScale using (doubles)
open import BinarySaturation using (Part)
import StemSeven.CoprimeSplit as CRT
import EighteenNinthLine
import EighteenTenPeriod as P
import ExponentTwentyFour
import EighteenElevenEight

Ten = P.Binary

private
  module Y = CRT.On (A 11) (c 11) using (full)
  abstract
    short : (t : Part (A 10)) → Period 8 (A 10) (fst t)
    short (x , q) = T.rec (S.squash₂ _ _) (λ { (k , r) → P.reduce k x
      (sym (doubles (A 10) k x) ∙ r) }) q

  module X = ExponentTwentyFour.At {A 10} (c 10) short using (chart; halve)

  abstract
    forty-eight : (x : fst (A 10)) → Period 48 (A 10) x
    forty-eight x = T.rec (S.squash₂ _ _) (λ { (v , t) → multiply (A 10) x 24 2
      ∙ cong (pos 24 ℤ[ A 10 ]·_) (sym t) ∙ send {n = 24} E₉ v (exponent v) }) (from-nine x)

abstract
  twenty-four : (x : fst (A 10)) → Period 24 (A 10) x
  twenty-four = X.halve forty-eight

  eight : (x : fst (A 11)) → Period 8 (A 11) x
  eight x = reduce 4 x (injective _
    (homPresℤ· E₁₁ x (pos 16) ∙ kernel (fst E₁₁ x) (J.suspends x)))

ten : GroupEquiv (Ten ⊕ C 3) (A 10)
ten = X.chart idGroupEquiv EighteenNinthLine.ten twenty-four

eleven : GroupEquiv Binary (A 11)
eleven = Y.full 8 eight

abstract
  twenty-nine-eleven : T.∥ GroupEquiv Long (A 11) ∥₁
  twenty-nine-eleven = T.rec T.squash₁ (λ { (x , t , p) →
    T.map (λ e → compGroupEquiv e eleven) (detects x t p) }) EighteenElevenEight.exists
