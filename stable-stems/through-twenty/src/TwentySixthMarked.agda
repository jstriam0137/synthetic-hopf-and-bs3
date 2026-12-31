{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthMarked where

-- π₂₆(S⁶) ≅ C₃₂ × C₄ × C₅ × C₃ × C₃. The short binary axis
-- doubles to ν₆κ₉ν₂₃ and stabilizes to the specified Toda half.
-- On the binary chart from S⁵, suspension is (a,b,c) ↦ (16b,2c).
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import TwentyLowerResults using (Sixth)
open import TwentyEtaConditional using (module Given)
open import DyadicPowers using (module Op)
open import KappaNuSquare using (X; κν²)
open import ThreeByThree using (Period)
open import TwentySixthExact using (A₆)
open import TwentySixthRise using (up)
import TwentySixthDoubles as D
import TwentyFourthSquare as W
open import TwentyFifthSuspension public using (twenty-five-five; E; boundary; last)
open import TwentySixthChart public using (long)
import TwentyFifthSuspension
open import TwentyChosenHalf using (half)
import TwentyChosenHalf as Stable
open Given half Stable.double public using (generator; double; stabilizes)
module Marked = TwentyFifthSuspension.With generator double
open Marked public using (formula)
open Marked.Six public using (first; second)

twenty-six-six : GroupEquiv Sixth A₆
twenty-six-six = Marked.twenty-six-six

abstract
  rise : Op.twice X (fst up generator) ≡ κν²
  rise = cong (Op.twice X) stabilizes ∙ Stable.double

  order : Period 4 A₆ generator
  order = fst (D.short generator double)

  exact : ¬ Period 2 A₆ generator
  exact p = W.live (sym double ∙ p)
