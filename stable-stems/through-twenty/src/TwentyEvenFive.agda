{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyEvenFive where

-- At five only S⁶ and S¹⁴ acquire a new James factor. On S⁶ use
-- the James commutator on α₂(11), and on S¹⁴ use the Whitehead
-- square on 48σ₂₇.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; K; module All)
open import PrimaryVanishing using (Free)
open import PrimaryHeight using (cancel)
open import PeriodCharts using (along; both; period)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StableStems.Vanishing using (fifth-stem)
open import StableStems.Third using (third-stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import MultipleLift using (module By; Divides)
open import PrimeTransfer using (module Along)
open import OddSphereFiniteness using (module Odd)
import PrimaryVanishing as Gap
import JamesPrimaryAxes
import RimProjection
import NineKernel
import OddWordRange as W
import TwentyFive as O
import FifteenThirdFiveMark as Lower
import FifteenCircleFive as Source
import FiveDouble
import ThirteenComplete
import FiniteCancellation
import UnstableInduction as Groups
import SeventeenOddPrimes as Prior

private
  u = inverse 5 2 3 1 refl
  v = inverse 5 3 2 1 refl
  module A (r : ℕ) = JamesPrimaryAxes.At r 19 3 u
  module J (r : ℕ) = A.J r

module Six where
  open A 1 public using (G; comm; module Primary)
  open J 1 public using (axis)
  private
    module V₀ = W.At 14 0 5 tt using (E²)
    module V₂ = W.At 14 2 5 tt using (E²; divides)
    module V₄ = W.At 14 4 5 tt using (E²; divides)
    module V₆ = W.At 14 6 5 tt using (E²; divides)
    low = compGroupHom V₀.E² V₂.E²
    high = compGroupHom V₄.E² V₆.E²
    E⁸ = compGroupHom low high
    abstract
      square : Divides 5 E⁸
      square = By.compose 5 low high
        (By.compose 5 V₀.E² V₂.E² FiveDouble.division (V₂.divides (W.three u v)))
        (By.compose 5 V₄.E² V₆.E² (V₄.divides (W.two u v)) (V₆.divides (W.one u)))

    module Transfer = Along 5 (π'-comm 16 {A = S₊∙ 3}) (J.high-comm 1) E⁸ square Source.reduced
      using (equivalence; target)
    module Step = Along 5 (J.high-comm 1) comm axis (J.divide-axis 1 O.five) Transfer.target

  open Step public using (reduce) renaming (target to reduced)
  chart : GroupEquiv (C 5) Primary.group
  chart = compGroupEquiv (compGroupEquiv Lower.chart Transfer.equivalence) Step.equivalence
  α₂ = fst E⁸ Lower.value
  generator = fst axis α₂

  abstract
    marked : fst (fst (fst chart) fone) ≡ generator
    marked = cong (fst axis) (cong (fst E⁸) Lower.at-one)

module Fourteen where
  open A 5 public using (G; comm; module Primary)
  private
    module R = A.Only 5 47 239 (inverse 5 48 2 19 refl) refl (seventh-stem 18) O.thirteen
      using (module Exact; reduce; reduced)
    module K₀ = NineKernel.James.Degree 12 32 using (E; attaching; preimage)

  P = K₀.attaching
  open R public using (reduced; reduce)
  open R.Exact K₀.E P (K₀.preimage (6 , refl) (5 , refl)) O.fifteen public

  abstract
    projection : fst (fst (fst chart) fone) ≡ fst P (pos 48 ℤ[ J.High 5 ]· ∣ σ 18 ∣₂)
    projection = marked ∙ cong (fst P)
      (cong (pos 48 ℤ[ J.High 5 ]·_) (seventh-stem-at-one 18))

private
  abstract
    high₄ : Free 5 (J.High 0)
    high₄ = FiniteCancellation.At.cancel (Groups.At.G 5 17) 5 (Odd.generated 2 16) Prior.Five.seven

    high₈ : Free 5 (J.High 2)
    high₈ x t = cancel {J.High 2} 5 3 v x t (Chart.period 2 _ (ThirteenComplete.stable 0) x)

    high₁₀ : Free 5 (J.High 3)
    high₁₀ x t = cancel {J.High 3} 5 504 (inverse 5 504 4 403 refl) x t
      (Chart.period 503 _ (All.eleven RimProjection.complete 6) x)

    high₁₂ : Free 5 (J.High 4)
    high₁₂ x t = cancel {J.High 4} 5 2 u x t (along 2 (All.nine RimProjection.complete 12)
      (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1))) x)

    high₁₆ : Free 5 (J.High 6)
    high₁₆ x _ = isContr→isProp (fifth-stem 24) _ _

    high₁₈ : Free 5 (J.High 7)
    high₁₈ x t = cancel {J.High 7} 5 24 (inverse 5 24 4 19 refl) x t
      (Chart.period 23 _ (third-stem 30) x)

    high₂₀ : Free 5 (J.High 8)
    high₂₀ x t = cancel {J.High 8} 5 2 u x t (Chart.period 1 _ (first 36) x)

abstract
  from-three : Free 5 (J.Low 0) → Free 5 (J.Target 0)
  from-three = Gap.At.along 5 (J.E 0) (J.divide 0 high₄)

  eight : Free 5 (J.Target 2)
  eight = Gap.At.along 5 (J.E 2) (J.divide 2 high₈) O.seven

  ten : Free 5 (J.Target 3)
  ten = Gap.At.along 5 (J.E 3) (J.divide 3 high₁₀) O.nine

  twelve : Free 5 (J.Target 4)
  twelve = Gap.At.along 5 (J.E 4) (J.divide 4 high₁₂) O.eleven

  sixteen : Free 5 (J.Target 6)
  sixteen = Gap.At.along 5 (J.E 6) (J.divide 6 high₁₆) O.fifteen

  eighteen : Free 5 (J.Target 7)
  eighteen = Gap.At.along 5 (J.E 7) (J.divide 7 high₁₈) O.seventeen

  twenty : Free 5 (J.Target 8)
  twenty = Gap.At.along 5 (J.E 8) (J.divide 8 high₂₀) O.nineteen

twenty-six-six : GroupEquiv (C 5) Six.Primary.group
twenty-six-six = Six.chart

thirty-four-fourteen : GroupEquiv (C 5) Fourteen.Primary.group
thirty-four-fourteen = Fourteen.chart
