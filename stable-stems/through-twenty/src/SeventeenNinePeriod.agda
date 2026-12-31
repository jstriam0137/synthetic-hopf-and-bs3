{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNinePeriod where

-- A class on S¹⁰ which suspends to zero and is killed by 2
-- is a multiple of 120 in the Whitehead summand. In particular
-- it is invisible after postcomposition into the S⁹ group.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms
open import ChosenCharts using (C; _⊕_)
open import BinaryFlagChart using (Triple)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along; both; times)
open import MarkedSeventh using (seventh-stem)
open import SeventeenNineKernel using (X; Y; P; E₉; kernel)
open import SixteenNineExact using (A₁₀; E₁₀; P₁₀)
open import LowProducts using (η)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
import CyclicKernelMultiple as K
import SixteenNineExact as Old
import SixteenMiddle
import NineClassification
import SeventeenTen

private
  module L = K.Cyclic P₁₀ E₁₀ Old.kernel SixteenMiddle.whitehead 239 (seventh-stem 10) 1 120 refl
    using (kill)

  cube : Killed 2 Triple
  cube = both {C 2} {C 2 ⊕ C 2} 2 (period 1 1)
    (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

abstract
  two : Killed 2 Y
  two x = T.rec (ST.squash₂ _ _) (λ e → along 2 e cube x) (NineClassification.classified 6)

  four : Killed 4 X
  four = K.extension P E₉ kernel 2 2 two (along 2 SeventeenTen.twenty-seven-ten cube)

  invisible : (x : fst A₁₀) → isInKer E₁₀ x → Period 2 A₁₀ x →
    isInKer (π'∘∙Hom 25 (η 6)) x
  invisible x z p = L.kill (π'∘∙Hom 25 (η 6)) (times {X} 30 4 four) x z p
