{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSevenEleven where

-- The integral fourteenth diagonal through S¹¹. Keep all low
-- choices inside a proposition and record the marked octonionic
-- axes in the stronger statements.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import FourteenSixComplete using (seven)
open import SevenBinaryBound using (Binary)
open import FourteenOctonionKernel using (σ²₉)
import EightFourChart as EightFour
import SixteenFourChart as SixteenFour
import SevenBinaryChart as Seven
import NineBinaryChart as Nine
import TenBinaryChart as Ten

G₇ = (C 8 ⊕ C 4) ⊕ C 3
G₈ = C 240 ⊕ G₇
G₉ = C 16 ⊕ C 4
G₁₀ = C 16 ⊕ C 2

abstract
  marked-seven : T.∥ EightFour.Mark Binary Seven.first ∥₁
  marked-seven = Seven.marked seven

  twenty-one-seven : T.∥ GroupEquiv G₇ (π'Gr 20 (S₊∙ 7)) ∥₁
  twenty-one-seven = Seven.seven seven

  twenty-two-eight : T.∥ GroupEquiv G₈ (π'Gr 21 (S₊∙ 8)) ∥₁
  twenty-two-eight = Seven.eight seven

  marked-nine : T.∥ SixteenFour.Mark (π'Gr 22 (S₊∙ 9)) σ²₉ ∥₁
  marked-nine = Nine.nine seven

  twenty-three-nine : T.∥ GroupEquiv G₉ (π'Gr 22 (S₊∙ 9)) ∥₁
  twenty-three-nine = T.map fst marked-nine

  marked-ten : T.∥ Ten.Q.Mark (π'Gr 23 (S₊∙ 10)) Ten.σ²₁₀ ∥₁
  marked-ten = Ten.marked seven

  marked-eleven : T.∥ Ten.Q.Mark (π'Gr 24 (S₊∙ 11)) Ten.σ²₁₁ ∥₁
  marked-eleven = Ten.next seven

  twenty-four-ten : T.∥ GroupEquiv G₁₀ (π'Gr 23 (S₊∙ 10)) ∥₁
  twenty-four-ten = T.map fst marked-ten

  twenty-five-eleven : T.∥ GroupEquiv G₁₀ (π'Gr 24 (S₊∙ 11)) ∥₁
  twenty-five-eleven = T.map fst marked-eleven
