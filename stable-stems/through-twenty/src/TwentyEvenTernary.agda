{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyEvenTernary where

-- The upper even spheres in stem twenty at three. The two extra
-- classes are [ι₁₄,ι₁₄]·80σ₂₇ and [ι₁₈,ι₁₈]·8ν₃₅. Their exact
-- normalizations use the chosen spherical Hopf projections.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; K; _⊕_; module All)
open import PrimaryVanishing using (Free)
open import PrimaryHeight using (cancel)
open import PeriodCharts using (along; both; period)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StableStems.Vanishing using (fifth-stem)
open import StableStems.Third using (third-stem; third-stem-at-one) renaming (generator to ν)
open import StableStems.SeventhRange renaming (projection to σ) using ()
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
import JamesPrimaryAxes
import RimProjection
import NineKernel
import OddWordRange as W
import TwentyOddTernary as O

private
  u = inverse 3 2 2 1 refl
  module A (r : ℕ) = JamesPrimaryAxes.At r 19 1 u
  abstract
    twelve : Free 3 (A.J.High 4)
    twelve x t = cancel {A.J.High 4} 3 2 u x t (along 2 (All.nine RimProjection.complete 12)
      (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1))) x)

    sixteen : Free 3 (A.J.High 6)
    sixteen x _ = isContr→isProp (fifth-stem 24) _ _

    twenty : Free 3 (A.J.High 8)
    twenty x t = cancel {A.J.High 8} 3 2 u x t (Chart.period 1 _ (first 36) x)

module Twelve where
  open A 4 public using (G; comm; E; module Primary)
  private
    module L = O.Eleven
    module R = A.Single 4 twelve L.reduced
  open R public using (reduced; reduce)
  open R.Mark 1 L.chart L.generator L.marked public

module Fourteen where
  open A 5 public using (G; comm; E; module Primary)
  private
    module L = O.Thirteen
    module R = A.Pair 5 79 239 (inverse 3 80 2 53 refl) refl
      (seventh-stem 18) L.reduced
    module J₀ = NineKernel.James.Degree 12 32
    module Pair = R.Exact J₀.E J₀.attaching (W.At.divides 19 10 3 tt (W.one u))
      (J₀.preimage (6 , refl) (5 , refl))

  P = J₀.attaching
  open R public using (reduced; reduce)
  open Pair.Mark 1 L.chart L.generator L.marked public

  abstract
    projection : fst (fst (fst chart) (fzero , fone)) ≡
      fst P (pos 80 ℤ[ A.J.High 5 ]· ∣ σ 18 ∣₂)
    projection = second ∙ cong (fst P)
      (cong (pos 80 ℤ[ A.J.High 5 ]·_) (seventh-stem-at-one 18))

module Sixteen where
  open A 6 public using (G; comm; E; module Primary)
  private
    module L = O.Fifteen
    module R = A.Single 6 sixteen L.reduced
  open R public using (reduced; reduce)
  open R.Mark 1 L.chart L.generator L.marked public

module Eighteen where
  open A 7 public using (G; comm; E; module Primary)
  private
    module L = O.Seventeen
    module R = A.Pair 7 7 23 (inverse 3 8 2 5 refl) refl
      (third-stem 30) L.reduced
    module J₀ = NineKernel.James.Degree 16 36
    module Pair = R.Exact J₀.E J₀.attaching (W.At.divides 19 14 3 tt (W.one u))
      (J₀.preimage (14 , refl) (13 , refl))

  P = J₀.attaching
  open R public using (reduced; reduce)
  open Pair.Mark 1 L.chart L.generator L.marked public

  abstract
    projection : fst (fst (fst chart) (fzero , fone)) ≡
      fst P (pos 8 ℤ[ A.J.High 7 ]· ∣ ν 30 ∣₂)
    projection = second ∙ cong (fst P)
      (cong (pos 8 ℤ[ A.J.High 7 ]·_) (third-stem-at-one 30))

module Twenty where
  open A 8 public using (G; comm; E; module Primary)
  private
    module L = O.Nineteen
    module R = A.Single 8 twenty L.reduced
  open R public using (reduced; reduce)
  open R.Mark 1 L.chart L.generator L.marked public

thirty-two-twelve : GroupEquiv (C 3) Twelve.Primary.group
thirty-two-twelve = Twelve.chart

thirty-four-fourteen : GroupEquiv (C 3 ⊕ C 3) Fourteen.Primary.group
thirty-four-fourteen = Fourteen.chart

thirty-six-sixteen : GroupEquiv (C 3) Sixteen.Primary.group
thirty-six-sixteen = Sixteen.chart

thirty-eight-eighteen : GroupEquiv (C 3 ⊕ C 3) Eighteen.Primary.group
thirty-eight-eighteen = Eighteen.chart

forty-twenty : GroupEquiv (C 3) Twenty.Primary.group
forty-twenty = Twenty.chart
