{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCircleAssembly where

-- Exponent contributions 1, 9, 4, 5, 1, 1, 2 in order.
import Cubical.HITs.Pushout as P
open import FourteenCircleLayer using (Size; first; initial; module Pair)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
import StemSeven.InitialDegree as Initial
import StemSeven.MiddleDegree as Middle
import EnhancedDegrees as D
import CircleSixPair
import FourteenCirclePairs as B

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; r₆; e₆; r₈; e₈; a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)

  module M = Middle.On t r₆ e₆ r₈ e₈ using (degree₃; degree₄)
  module A₃ = Pair 0 a₄ a₅ (first a₃) using (B; carry; g; next)
  module A₄ = Pair 2 a₆ a₇ A₃.next
  module A₅ = Pair 4 a₈ a₉ A₄.next
  module A₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module A₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module A₈ = Pair 10 a₁₄ a₁₅ A₇.next

  abstract
    two : Size 1 (P.cofib a₃)
    two = initial a₃ (B.Two.bound a₃ (Initial.On.pointed e))

    three : Size 9 A₃.B
    three = A₃.carry 1 9 two (B.Three.bound A₃.g M.degree₃)

    four : Size 36 A₄.B
    four = A₄.carry 9 4 three (B.Four.bound A₄.g M.degree₄)

    five : Size 180 A₅.B
    five = A₅.carry 36 5 four (B.Five.bound A₅.g (D.On.five e))

    six : Size 180 A₆.B
    six = A₆.carry 180 1 five (B.Six.bound A₆.g (CircleSixPair.On.pointed earlier))

    seven : Size 180 A₇.B
    seven = A₇.carry 180 1 six (B.Seven.bound A₇.g (Long.pointed earlier))

    eight : Size 360 A₈.B
    eight = A₈.carry 180 2 seven (B.Eight.bound A₈.g (Model.pointed s))
