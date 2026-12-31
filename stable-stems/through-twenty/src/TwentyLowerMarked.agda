{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyLowerMarked where

-- Put the suspension of ν₄κ₇ν₂₁ on the last binary axis of S⁵.
-- Its stable image is the nonzero double of any S⁶ short generator
-- obtained from the bracket ⟨ν₆,η₉,E⁷x⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import OrderedBinaryBasis using (axis)
open import TwentyFifthBinarySelection using (Binary)
open import TwentySixthExact using (A₅; E₅)
open import TwentyLowerIntegral using (Fifth; module Five)
import TwentyLowFactors
import TwentyFourthSquare as Mark

v : fst Binary
v = Mark.five , Mark.on-five
abstract
  live : ¬ (v ≡ GroupStr.1g (snd Binary))
  live e = Mark.live (cong (fst E₅) (cong fst e) ∙ IsGroupHom.pres1 (snd E₅))

module Basis = Five.Mark v live
module S₅ = TwentyLowFactors.F₅.With Five.period Basis.chart

twenty-five-five : GroupEquiv Fifth A₅
twenty-five-five = S₅.table
abstract
  last : fst (fst twenty-five-five) (axis 2 , fzero) ≡ Mark.five
  last = S₅.binary (axis 2) ∙ cong fst Basis.marked
