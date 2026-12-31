{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenUpperComplete where

-- The final four unstable groups in the fourteenth diagonal.
-- Only this instantiation needs the Hopf invariant one theorem.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module FourteenTopCompletion where
  -- The two inputs are FourteenSixComplete.seven from the low
  -- diagonal and FifteenSquareLive.nonzero from Hopf invariant one.
  -- Keeping the latter separate avoids reloading the full HIO proof.

  private module FourteenthLastTest where
    -- With the S⁷ and S¹⁵ calculations in hand, the exceptional
    -- Whitehead relation 12[ι₁₂,ν₁₂] = 0 is equivalent to the single
    -- order-two test [ι₁₄,η₁₄] ≠ 0 on the fourteen-sphere.

    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import DoubleAxis using (module Four)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.Morphisms using (isInjective)
    open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
    open import StemThree.FiniteFamilyBound using (Bound)
    open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
    open import CyclicKernel using (product)
    open import FourteenthCorrection using (A₁₃)
    open import FourteenTwelfthColumn using (Null)
    open import FourteenTwelfthSplit using (A₁₁; q)
    open import FourteenMiddleCharts using (onto; necessary)
    open import FourteenthLifts using (thirteen; fourteen)
    open import FourteenTopAxes hiding (top)
    open import FiniteKernelLift using (Family; chart; module Along)
    import SevenBinaryChart as Seven
    import TenBinaryChart as Ten
    import FifteenSquareMark as F

    import FourteenStable as Stable
    import ThirteenthSquareEta as Previous

    Test = ¬ (Q₁₄.w ≡ 1π' 28)

    module Given (low : Seven.Live) (high : F.Live) where
      private
        -- For the bound we only need eight labels. Apply the integral
        -- extension theorem to the marked stable chart on S¹⁶.
        module Top = Four.Over (π'-comm 27 {A = S₊∙ 15}) F.E F.half F.square high
          F.twice-square F.twice F.square-suspends-to-zero (F.At.kernel high)
          Stable.chart (F.At.mark high ∙ sym Stable.square)
        module Next = Along E₁₄ fourteen
        module Down = Along E₁₃ thirteen
        module Across = Along q onto

        abstract
          small : Bound 32 (fst A₁₁)
          small l xs = T.rec T.squash₁ (λ e →
            group-equiv-bound e (product (fin-bound 16) (fin-bound 2)) l xs) (Ten.twenty-five-eleven low)

          upper : T.∥ Family 8 (fst A₁₅) ∥₁
          upper = T.map (λ e → chart 4 2 (fst (fst e))) (Top.classified F.suspension-onto)

          twice : Test → T.∥ Family 16 (fst A₁₄) ∥₁
          twice h = T.rec T.squash₁ (λ a → Next.With.At.double a Q₁₄.w Q₁₄.killed h) upper

          four : Test → T.∥ Family 32 (fst A₁₃) ∥₁
          four h = T.rec T.squash₁ (λ a → Down.With.At.double a Q₁₃.w Q₁₃.killed
            (Previous.live low)) (twice h)

          mono : Test → isInjective q
          mono h = T.rec (isPropIsInjective q) (λ a → Across.With.exact a small) (four h)

      abstract
        forward : Test → Null
        forward h = necessary (mono h)

        backward : Null → Test
        backward h = With.first-live (Previous.upper low h)

        top : Test → Live
        top h = Previous.upper low (forward h)

  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquivDirProd; compGroupEquiv; idGroupEquiv)
  open import ChosenCharts using (C; _⊕_)
  open import FourteenTwelfthColumn using (Null)
  open FourteenthLastTest using (Test)
  import SevenBinaryChart as Seven
  import FifteenSquareMark as F
  import FourteenStable as Stable
  import FourteenTopAxes as Axes
  import FourteenUpperCharts as Upper
  import FourteenMiddleCharts as Middle
  import ThirteenthSquareEta as Previous
  import FourteenthWhitehead as Whitehead
  module Last = FourteenthLastTest

  module Given (low : Seven.Live) (high : F.Live) where
    abstract
      test : Test
      test = Whitehead.next (Previous.live low)

      relation : Null
      relation = Last.Given.forward low high test

      order : Axes.Live
      order = Last.Given.top low high test

    module Marked = Axes.With order
    module Top = Upper.From Stable.chart Stable.square Stable.exponent order
    module Mid = Middle.With relation

    open Top public using (twenty-seven-thirteen; twenty-eight-fourteen; twenty-nine-fifteen)

    abstract
      twenty-six-twelve : T.∥ GroupEquiv (C 12 ⊕ (C 16 ⊕ C 2)) (π'Gr 25 (S₊∙ 12)) ∥₁
      twenty-six-twelve = T.map (λ e →
        compGroupEquiv (GroupEquivDirProd idGroupEquiv e) Mid.twelve-equiv) twenty-seven-thirteen

open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; _⊕_)
open import FourteenthCorrection public using (wν)
open import FourteenTwelfthColumn public using (six-live; four-live)
open import FourteenTopAxes public using
  (σ²₁₃; σ²₁₄; σ²₁₅; module Q₁₃; module Q₁₄)
import FourteenTopAxes as Axes
import FifteenSquareMark as F

import FourteenSixComplete
import FifteenSquareLive

private
  module Closed = FourteenTopCompletion.Given FourteenSixComplete.seven FifteenSquareLive.nonzero

abstract
  twenty-six-twelve : T.∥ GroupEquiv (C 12 ⊕ (C 16 ⊕ C 2)) (π'Gr 25 (S₊∙ 12)) ∥₁
  twenty-six-twelve = Closed.twenty-six-twelve

  twenty-seven-thirteen : T.∥ GroupEquiv (C 16 ⊕ C 2) (π'Gr 26 (S₊∙ 13)) ∥₁
  twenty-seven-thirteen = Closed.twenty-seven-thirteen

twenty-eight-fourteen : GroupEquiv (C 8 ⊕ C 2) (π'Gr 27 (S₊∙ 14))
twenty-eight-fourteen = Closed.twenty-eight-fourteen

twenty-nine-fifteen : GroupEquiv (C 4 ⊕ C 2) (π'Gr 28 (S₊∙ 15))
twenty-nine-fifteen = Closed.twenty-nine-fifteen

open Closed public using () renaming (relation to twelve-ν)
open Closed.Mid public using (passage; twelve-equiv) renaming (marked to marked-twelve)
open Closed.Top public using (compatible)
  renaming (marked to marked-thirteen; first to marked-fourteen; second to marked-fifteen)

open Closed.Marked public using ()
  renaming (first-mark to four-σ²; second-mark to eight-σ²;
    first-live to fourteen-live; second-live to thirteen-live)
open FifteenSquareLive public using () renaming (nonzero to fifteen-live)

abstract
  twice-σ² : pos 2 ℤ[ Axes.A₁₅ ]· σ²₁₅ ≡ F.square
  twice-σ² = Axes.top fifteen-live
