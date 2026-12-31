{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenTenTransfer where

-- In π₂₉(S¹⁰) only the first odd-primary axis survives suspension.
-- The correction just beyond the third James word is controlled by
-- the iterated Whitehead product.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; K)
open import PeriodCharts using (along; both; period)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
import TenLetterComparison as Upper
import TenthWhiteheadReduction as Next
import EighteenTenthWhitehead as Triple
import Cubical.HITs.SetTruncation as S
import NineClassification
import OddJamesPrimary
import CoprimeComparison
import DropSecondAxis

module Axes = OddJamesPrimary.Odd 3 1 18
open Axes public using (E; pair; kill)
  renaming (Low to X; High to D; Target to Y; axis to P; square to split)
E² = compGroupHom E Next.E

private
  abstract
    ninth : Killed 2 (Stem.G 9 10)
    ninth x = T.rec (S.squash₂ _ _) (λ e → along 2 e
      (both {C 2} {K} 2 (period 1 1) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))) x)
      (NineClassification.classified 10)

  module Later (h : Upper.James) (a : Upper.Agreement h) =
    Next.On h a Triple.value Triple.nonzero (Triple.On.kernel h a) (Chart.period 1 _ (first 25))

  abstract
    detect : (v : fst Y) → isInKer Next.E v → isInIm P (pos 2 ℤ[ Y ]· v)
    detect v t = T.rec T.squash₁ (λ { (h , a) → Later.detect h a v t }) Upper.extension

    lifts : (y : fst Next.B) → isInIm Next.E (pos 2 ℤ[ Next.B ]· y)
    lifts y = T.rec T.squash₁ (λ { (h , a) → Later.lifts h a ninth y }) Upper.extension

  module Sat = CoprimeComparison.Along 3 Axes.J.comm Next.E
  module Step = DropSecondAxis.Along 2 Axes.J.comm E P Next.E split kill detect
    (Sat.saturated 2 2 1 refl lifts)

abstract
  square : Divides 3 E²
  square = Step.drop
