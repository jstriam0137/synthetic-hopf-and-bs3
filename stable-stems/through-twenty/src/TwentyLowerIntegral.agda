{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyLowerIntegral where

-- The elementary binary group on S⁵ has an ordered basis obtained
-- by suspending S⁴ classes. The long summand on S⁶ is the marked
-- James boundary of ρ₁₃. Any choice of the order-four complement
-- gives the integral chart, with the three odd coordinates fixed.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import ChosenCharts using (C; _⊕_)

private module TwentySixthExponent where
  -- The James target has binary exponent sixteen. After multiplication
  -- by sixteen every binary class therefore lifts to the elementary
  -- group on S⁵, giving an exponent bound of thirty-two on S⁶.
  open import Cubical.Data.Nat using (ℕ; suc; _^_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse; Inverse; compose)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import PeriodCharts using (along; both; period)
  open import RelativeMultiple using (Killed)
  open import OddSphereFiniteness using (module Odd)
  open import TwentySixthLower using (Model)
  open import TwentySixthExact
  import PrimaryHeight
  import BinaryReach
  import SixJames

  Five = (r : ℕ) (x : fst A₅) → Period (2 ^ r) A₅ x → Period 2 A₅ x
  Six = (r : ℕ) (x : fst A₆) → Period (2 ^ r) A₆ x → Period 32 A₆ x

  module From (e : GroupEquiv Model Y) (two : Five) where
    private
      c = π'-comm 24 {A = S₊∙ 11}
      S = Torsion.scale Y c 16
      Q = Torsion.scale A₆ c₆ 16

      abstract
        total : Killed 240 Y
        total = along 240 e (both {C 16 ⊕ C 2} {C 3 ⊕ C 5} 240
          (both {C 16} {C 2} 240 (period 15 15) (period 1 120))
          (both {C 3} {C 5} 240 (period 2 80) (period 4 48)))

        sixteen : (k : ℕ) (x : fst Y) → Period (2 ^ k) Y x → Period 16 Y x
        sixteen k x t = PrimaryHeight.cancel {Y} 15 (2 ^ k) (odd k) (fst S x)
          (sym (multiply Y x 15 16) ∙ total x) (send {n = 2 ^ k} S x t)
          where
          odd : (n : ℕ) → Inverse 15 (2 ^ n)
          odd 0 = inverse 15 1 1 0 refl
          odd (suc n) = compose (inverse 15 2 8 1 refl) (odd n)

      module Given (h : SixJames.James) (p : SixJames.Agreement h) where
        abstract
          exponent : Six
          exponent k x t = multiply A₆ x 2 16 ∙ T.rec (GroupStr.is-set (snd A₆) _ _)
            (λ { (v , q , j , w) → cong (pos 2 ℤ[ A₆ ]·_) (sym q)
              ∙ send {n = 2} E₅ v (two j v w) })
            (BinaryReach.lift c₅ E₅ k _ (send {n = 2 ^ k} Q x t)
              (On.exact h p (fst Q x) (homPresℤ· (H h) x (pos 16)
                ∙ sixteen k _ (send {n = 2 ^ k} (H h) x t))) (Odd.bounded 1 19))

    abstract
      target : (k : ℕ) (x : fst Y) → Period (2 ^ k) Y x → Period 16 Y x
      target = sixteen

      exponent : Six
      exponent k x t = T.rec (GroupStr.is-set (snd A₆) _ _)
        (λ { (h , p) → Given.exponent h p k x t }) SixJames.extension

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import BinaryFlagChart using (Triple)
open import FifteenComplete using (twenty-six-eleven)
open import TwentySixthExact using (A₅; A₆)
open import TwentySixthChart using (Short; Model)
import TwentySixthChart

import TwentyLowerAscent
import TwentyMiddleSizes
import TwentyLowFactors

module Bounds = TwentyLowerAscent.With TwentyMiddleSizes.seven
module Five = Bounds.Five
module Six = TwentySixthChart.At TwentyLowerAscent.six TwentyMiddleSizes.seven
module Power = TwentySixthExponent.From twenty-six-eleven Five.period
module S₅ = TwentyLowFactors.F₅.With Five.period Five.chart
private module S₆ = TwentyLowFactors.F₆ Power.exponent

Fifth = Triple ⊕ C 3
Sixth = Model ⊕ (C 5 ⊕ (C 3 ⊕ C 3))

abstract
  twenty-five-five : GroupEquiv Fifth A₅
  twenty-five-five = S₅.table

-- Choosing the short axis specifies both factors of the chart on S⁶.
module With (y : fst A₆) (p : Short y) where
  module Axes = Six.With y p
  module Integral = S₆.With Axes.chart
